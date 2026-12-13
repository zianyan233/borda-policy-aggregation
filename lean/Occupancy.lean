import Threshold

/-!
# Uniform-transition occupation tables

For the construction each state's total occupancy is the same positive
constant c. The three-state voter reads three entries of the table and
the opposing guard reads a fourth. Neither access pattern presupposes a
deterministic policy.
-/

noncomputable section
open Finset
open scoped Classical
namespace BordaCut

abbrev State (V E : Type*) := V ⊕ (E × Bool)

/-- The two entries in a row are the occupancies of actions 0 and 1. -/
structure Rows (I : Type*) (c : ℝ) where
  entry : I → Bool → ℝ
  nonneg : ∀ i b, 0 ≤ entry i b
  total : ∀ i, entry i false + entry i true = c

namespace Rows
variable {I V E : Type*} {c : ℝ} (d : Rows I c)

def one (i : I) : ℝ := d.entry i true / c

theorem box (hc : 0 < c) (i : I) : UnitBox (d.one i) := by
  refine ⟨div_nonneg (d.nonneg i true) hc.le,(div_le_iff₀ hc).mpr ?_⟩
  linarith only [d.total i,d.nonneg i false]

theorem opposite (hc : 0 < c) (i : I) :
    d.entry i false/c = 1 - d.one i := by
  have eq : d.entry i false/c + d.entry i true/c = 1 := by
    rw [← add_div,d.total,div_self hc.ne']
  exact eq_sub_of_add_eq eq

def toRows (hc : 0 < c) (x : I → ℝ) (hx : Good x) : Rows I c where
  entry i b := if b then x i * c else (1-x i) * c
  nonneg i b := by
    cases b
    · exact mul_nonneg (sub_nonneg.mpr (hx i).2) hc.le
    · exact mul_nonneg (hx i).1 hc.le
  total i := by
    change (1-x i)*c + x i*c = c
    ring

theorem roundtrip (hc : 0 < c) (x : I → ℝ) (hx : Good x) :
    (toRows hc x hx).one = x := by
  funext i
  change x i * c / c = x i
  exact mul_div_cancel_right₀ (x i) hc.ne'

def combine (x : V → ℝ) (a b : E → ℝ) : State V E → ℝ
  | .inl i => x i
  | .inr (e,false) => a e
  | .inr (e,true) => b e

theorem combine_good {x : V → ℝ} {a b : E → ℝ}
    (hx : Good x) (ha : Good a) (hb : Good b) : Good (combine x a b) := by
  rintro (i | ⟨e,s⟩)
  · exact hx i
  · cases s
    · exact ha e
    · exact hb e

def vote (i j l : I) : ℝ :=
  H ((d.entry i true + d.entry j false + d.entry l true)/c) + d.entry l false/c

theorem vote_eq (hc : 0 < c) (i j l : I) :
    d.vote i j l = arm (d.one i) (d.one j) (d.one l) := by
  rw [vote,add_div,add_div,d.opposite hc,d.opposite hc,arm]
  change H (d.one i + (1-d.one j) + d.one l) + (1-d.one l) = _
  rw [show d.one i + (1-d.one j) = 1+d.one i-d.one j by ring]

end Rows

namespace Network
variable {V E : Type*} [Fintype E] (G : Network V E) {c : ℝ}

def rawScore (d : Rows (State V E) c) : ℝ :=
  ∑ e : E, (d.vote (.inl (G.left e)) (.inl (G.right e)) (.inr (e,false)) +
      d.vote (.inl (G.right e)) (.inl (G.left e)) (.inr (e,true)))

theorem rows_score (hc : 0 < c) (d : Rows (State V E) c) :
    G.rawScore d = G.score (fun v => d.one (.inl v))
      (fun e => d.one (.inr (e,false))) (fun e => d.one (.inr (e,true))) := by
  unfold rawScore score
  refine sum_congr rfl ?_
  intro e _
  rw [d.vote_eq hc,d.vote_eq hc,pairScore]

/-- The Max-Cut threshold is equivalent to the Borda threshold over
all nonnegative two-action occupancy tables of the prescribed row sum. -/
theorem rows_threshold [Fintype V] (hc : 0 < c) (t : ℝ) :
    (∃ d : Rows (State V E) c, target (Fintype.card E) t ≤ G.rawScore d) ↔
      ∃ b, t ≤ G.cut b := by
  rw [← G.threshold t]
  constructor
  · rintro ⟨d,h⟩
    rw [G.rows_score hc d] at h
    exact ⟨fun i => d.one (.inl i),fun e => d.one (.inr (e,false)),
      fun e => d.one (.inr (e,true)),fun i => d.box hc (.inl i),fun e => d.box hc (.inr (e,false)),
      fun e => d.box hc (.inr (e,true)), h⟩
  · rintro ⟨x,a,b,hx,ha,hb,h⟩
    refine ⟨Rows.toRows hc _ (Rows.combine_good hx ha hb),?_⟩
    rw [G.rows_score hc,Rows.roundtrip]
    exact h

end Network
end BordaCut
