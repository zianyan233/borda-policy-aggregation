import Cut

/-!
# The exact threshold, all maximizers and the approximation transfer
-/

noncomputable section
open Finset
open scoped Classical
namespace BordaCut

def target (m : ℕ) (t : ℝ) : ℝ := m*(7/3:ℝ) + (1/2)*t

theorem target_le {m : ℕ} {x y : ℝ} :
    target m x ≤ target m y ↔ x ≤ y := by
  unfold target
  constructor <;> intro h <;> linarith only [h]

namespace Network
variable {V E : Type*} [Fintype E] (G : Network V E)

def score (x : V → ℝ) (a b : E → ℝ) : ℝ :=
  ∑ e : E, pairScore (x (G.left e)) (x (G.right e)) (a e) (b e)

theorem decompose (x : V → ℝ) :
    target (Fintype.card E) (G.relaxation x) =
    ∑ e : E, (7/3 + disagree (x (G.left e)) (x (G.right e))/2) := by
  unfold target relaxation
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Finset.mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  ring

omit [Fintype E] in
theorem point_le {x : V → ℝ} {a b : E → ℝ}
    (hx : Good x) (ha : Good a) (hb : Good b) (e : E) :
    pairScore (x (G.left e)) (x (G.right e)) (a e) (b e) ≤
      7/3 + disagree (x (G.left e)) (x (G.right e))/2 := by
  exact (edge_envelope (hx _) (hx _) (ha e) (hb e)).trans
    (sub_le_self _ (div_nonneg (add_nonneg (ha e).1 (hb e).1) (by norm_num)))

theorem score_le {x : V → ℝ} {a b : E → ℝ}
    (hx : Good x) (ha : Good a) (hb : Good b) :
    G.score x a b ≤ target (Fintype.card E) (G.relaxation x) := by
  rw [G.decompose]
  exact sum_le_sum fun e _ => G.point_le hx ha hb e

theorem bits_score (c : V → Bool) :
    G.score (fun i => bit (c i)) (fun _ => 0) (fun _ => 0) =
      target (Fintype.card E) (G.cut c) := by
  rw [← G.relaxation_bits c,G.decompose]
  exact sum_congr rfl fun e _ =>
    endpoint_value (bit_endpoint (c (G.left e))) (bit_endpoint (c (G.right e)))

theorem decode [Fintype V] {x : V → ℝ} {a b : E → ℝ}
    (hx : Good x) (ha : Good a) (hb : Good b) :
    ∃ c, G.score x a b ≤ target (Fintype.card E) (G.cut c) := by
  obtain ⟨c,hc⟩ := G.round hx
  exact ⟨c,(G.score_le hx ha hb).trans (target_le.mpr hc)⟩

theorem threshold [Fintype V] (t : ℝ) :
    (∃ x a b, Good x ∧ Good a ∧ Good b ∧
      target (Fintype.card E) t ≤ G.score x a b) ↔
      ∃ c, t ≤ G.cut c := by
  constructor
  · rintro ⟨x,a,b,hx,ha,hb,h⟩
    obtain ⟨c,hc⟩ := G.decode hx ha hb
    exact ⟨c,target_le.mp (h.trans hc)⟩
  · rintro ⟨c,hc⟩
    exact ⟨_,_,_,good_bits c,good_zero,good_zero,
      (target_le.mpr hc).trans_eq (G.bits_score c).symm⟩

theorem maximum [Fintype V] :
    ∃ c, (∀ d, G.cut d ≤ G.cut c) ∧
      G.score (fun i => bit (c i)) (fun _ => 0) (fun _ => 0) =
        target (Fintype.card E) (G.cut c) ∧
      ∀ x a b, Good x → Good a → Good b →
        G.score x a b ≤ target (Fintype.card E) (G.cut c) := by
  obtain ⟨c,hc⟩ := G.maximizing
  refine ⟨c,hc,G.bits_score c,?_⟩
  intro x a b hx ha hb
  obtain ⟨d,hd⟩ := G.decode hx ha hb
  exact hd.trans (target_le.mpr (hc d))

/-- Any score-maximizing policy is deterministic at the incident vertices
and uses the zero action coordinate at every private state. -/
theorem rigid [Fintype V] {x : V → ℝ} {a b : E → ℝ}
    (hx : Good x) (ha : Good a) (hb : Good b)
    (opt : ∀ c, target (Fintype.card E) (G.cut c) ≤ G.score x a b) (e : E) :
    a e = 0 ∧ b e = 0 ∧ Endpoint (x (G.left e)) ∧ Endpoint (x (G.right e)) := by
  obtain ⟨c,hc⟩ := G.round hx
  have hup := (target_le.mpr hc).trans (opt c)
  rw [G.decompose] at hup
  apply equality_forces_endpoints (hx _) (hx _) (ha e) (hb e)
  refine le_antisymm (G.point_le hx ha hb e) (le_of_not_gt fun hg => ?_)
  exact (not_lt.mpr hup) (sum_lt_sum (fun i _ => G.point_le hx ha hb i)
    ⟨e,mem_univ e,hg⟩)

/-- The size and error bounds for a polynomial-time approximation transfer. -/
theorem transfer [Fintype V] {c : V → Bool} (hc : ∀ d, G.cut d ≤ G.cut c)
    {x : V → ℝ} {a b : E → ℝ} (hx : Good x) (ha : Good a) (hb : Good b) :
    target (Fintype.card E) (G.cut c) ≤ (31/6)*G.cut c ∧
    ∃ d, G.cut c - G.cut d ≤
      2*(target (Fintype.card E) (G.cut c) - G.score x a b) := by
  obtain ⟨v,hv⟩ := G.half
  obtain ⟨d,hd⟩ := G.decode hx ha hb
  unfold target at hd ⊢
  exact ⟨by linarith only [hv,hc v],d,by linarith only [hd]⟩

end Network
end BordaCut
