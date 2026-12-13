import Rank
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Basic

/-!
# Finite cuts and coordinate rounding

The incidence representation requires no vertex order or degree assumptions.
Parallel edges are harmless. The hardness construction uses simple graphs.
-/

noncomputable section
open Finset
open scoped Classical
namespace BordaCut

structure Network (V E : Type*) where
  left : E → V
  right : E → V
  proper : ∀ e, left e ≠ right e

def bit (x : Bool) : ℝ := if x then 1 else 0

theorem bit_endpoint (x : Bool) : Endpoint (bit x) := by
  cases x <;> norm_num [Endpoint,bit]

def Good {I : Type*} (x : I → ℝ) : Prop := ∀ i, UnitBox (x i)

theorem good_bits {I : Type*} (b : I → Bool) : Good (fun i => bit (b i)) :=
  fun i => (bit_endpoint (b i)).box

theorem good_zero {I : Type*} : Good (fun _ : I => 0) :=
  fun _ => ⟨le_rfl,zero_le_one⟩

namespace Network
variable {V E : Type*} [Fintype E] (G : Network V E)

/-- Cut cardinality viewed as a real sum of indicators. -/
def cut (b : V → Bool) : ℝ :=
  ∑ e : E, if b (G.left e) = b (G.right e) then (0 : ℝ) else 1

def relaxation (x : V → ℝ) : ℝ :=
  ∑ e : E, disagree (x (G.left e)) (x (G.right e))

theorem relaxation_bits (b : V → Bool) :
    G.relaxation (fun i => bit (b i)) = G.cut b := by
  unfold relaxation cut
  apply Finset.sum_congr rfl
  intro e _
  change disagree (bit (b (G.left e))) (bit (b (G.right e))) = _
  cases b (G.left e) <;> cases b (G.right e) <;> norm_num [bit,disagree]

theorem affine (i : V) (x : V → ℝ) :
    G.relaxation x = (1-x i)*G.relaxation (Function.update x i 0)
        + x i * G.relaxation (Function.update x i 1) := by
  unfold relaxation
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hl : G.left e = i
  · have hr : G.right e ≠ i := fun h => G.proper e (hl.trans h.symm)
    simp only [hl, Function.update_self, Function.update_of_ne hr, disagree]
    ring
  · by_cases hr : G.right e = i
    · simp only [hr, Function.update_self, Function.update_of_ne hl, disagree]
      ring
    · simp only [Function.update_of_ne hl, Function.update_of_ne hr]
      ring

theorem improve (i : V) {x : V → ℝ} (hx : Good x) :
    ∃ z : ℝ, Endpoint z ∧ G.relaxation x ≤ G.relaxation (Function.update x i z) := by
  have h := G.affine i x
  rcases le_total (G.relaxation (Function.update x i 0))
      (G.relaxation (Function.update x i 1)) with hle | hle
  · refine ⟨1,Or.inr rfl,?_⟩
    linarith only [h,mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (hx i).2)]
  · refine ⟨0,Or.inl rfl,?_⟩
    linarith only [h,mul_le_mul_of_nonneg_left hle (hx i).1]

theorem round_set (S : Finset V) {x : V → ℝ} (hx : Good x) :
    ∃ y : V → ℝ, Good y ∧ (∀ i ∈ S, Endpoint (y i)) ∧
      G.relaxation x ≤ G.relaxation y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,hx,fun i hi => False.elim (notMem_empty i hi),le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨y,hy,hS,hxy⟩ := ih
    obtain ⟨z,hz,hyz⟩ := G.improve i hy
    refine ⟨Function.update y i z,?_,?_,hxy.trans hyz⟩
    · intro j
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
        exact hz.box
      · rw [Function.update_of_ne h]
        exact hy j
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact hz
      · have h : j ≠ i := fun eq => hi (eq ▸ hj)
        rw [Function.update_of_ne h]
        exact hS j hj

theorem round [Fintype V] {x : V → ℝ} (hx : Good x) :
    ∃ b : V → Bool, G.relaxation x ≤ G.cut b := by
  obtain ⟨y,_,hE,hle⟩ := G.round_set univ hx
  let b := fun i => if y i = 0 then false else true
  have eq : (fun i => bit (b i)) = y := by
    funext i
    rcases hE i (mem_univ i) with h | h <;> norm_num [b,h,bit]
  exact ⟨b,by rw [← G.relaxation_bits b,eq]; exact hle⟩

theorem half [Fintype V] : ∃ b : V → Bool, (Fintype.card E : ℝ)/2 ≤ G.cut b := by
  obtain ⟨b,h⟩ := G.round (x := fun _ => 1/2) (by intro i; norm_num [UnitBox])
  refine ⟨b,?_⟩
  have e : G.relaxation (fun _ => 1/2) = (Fintype.card E : ℝ)/2 := by
    unfold relaxation disagree
    rw [Finset.sum_const,card_univ,nsmul_eq_mul]
    ring
  exact e.ge.trans h

theorem maximizing [Fintype V] : ∃ b, ∀ d, G.cut d ≤ G.cut b := by
  obtain ⟨b,_,h⟩ := Finset.univ.exists_max_image G.cut Finset.univ_nonempty
  exact ⟨b, fun d => h d (mem_univ d)⟩

end Network
end BordaCut
