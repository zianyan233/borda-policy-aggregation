import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank functions of the sparse binary rewards

The three-state CDF is entered as the explicit clipped cubic.  The derivation
of the volume formula from intrinsic uniform occupancy is in the paper.
All polynomial bounds below are over real policy coordinates.
-/

noncomputable section
namespace BordaCut

def UnitBox (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
def Endpoint (x : ℝ) : Prop := x = 0 ∨ x = 1

theorem Endpoint.box {x : ℝ} (h : Endpoint x) : UnitBox x := by
  rcases h with rfl | rfl <;> norm_num [UnitBox]

def H (t : ℝ) : ℝ :=
  ((max t 0)^3 - 3*(max (t-1) 0)^3 + 3*(max (t-2) 0)^3 - (max (t-3) 0)^3) / 6

theorem low {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1) : H s = s^3/6 := by
  rw [H, max_eq_left hs, max_eq_right (sub_nonpos.mpr h),
    max_eq_right (show s-2 ≤ 0 by linarith only [h]),
    max_eq_right (show s-3 ≤ 0 by linarith only [h])]
  ring

theorem middle {s : ℝ} (hs : 1 ≤ s) (h : s ≤ 2) :
    H s = (s^3 - 3*(s-1)^3)/6 := by
  rw [H, max_eq_left (show 0 ≤ s by linarith only [hs]),
    max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr h),
    max_eq_right (show s-3 ≤ 0 by linarith only [h])]
  ring

theorem high {s : ℝ} (hs : 2 ≤ s) (h : s ≤ 3) :
    H s = 1 - (3-s)^3/6 := by
  rw [H, max_eq_left (show 0 ≤ s by linarith only [hs]),
    max_eq_left (show 0 ≤ s-1 by linarith only [hs]),
    max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr h)]
  ring

private theorem cube_bound {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    y^3/6 - x^3/6 ≤ (3/4)*(y-x) := by
  have a := mul_le_mul (h.trans hy) (h.trans hy) hx zero_le_one
  have b := mul_le_mul (h.trans hy) hy (hx.trans h) zero_le_one
  have c := mul_le_mul hy hy (hx.trans h) zero_le_one
  have hq : 0 ≤ 9 - 2*(x*x+x*y+y*y) := by linarith only [a,b,c]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hq]

private def Slope (s t : ℝ) : Prop := H t - H s ≤ (3/4)*(t-s)

private theorem Slope.concat {s t u : ℝ} (h : Slope s t) (g : Slope t u) :
    Slope s u := by
  unfold Slope at *
  linarith only [h,g]

private theorem slope_low {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    Slope s t := by
  rw [Slope, low hs (h.trans ht), low (hs.trans h) ht]
  exact cube_bound hs h ht

private theorem slope_mid {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) (ht : t ≤ 2) :
    Slope s t := by
  rw [Slope, middle hs (h.trans ht), middle (hs.trans h) ht]
  have hq := add_nonneg (sq_nonneg (s+t-3)) (add_nonneg (sq_nonneg (s-3/2))
    (sq_nonneg (t-3/2)))
  linarith only [mul_nonneg (sub_nonneg.mpr h) hq]

private theorem slope_high {s t : ℝ} (hs : 2 ≤ s) (h : s ≤ t) (ht : t ≤ 3) :
    Slope s t := by
  rw [Slope, high hs (h.trans ht), high (hs.trans h) ht]
  linarith only [cube_bound (sub_nonneg.mpr ht) (sub_le_sub_left h 3)
    (show 3-s ≤ 1 by linarith only [hs])]

private theorem slope_tail {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) (ht : t ≤ 3) :
    Slope s t := by
  rcases le_total t 2 with ht2 | ht2
  · exact slope_mid hs h ht2
  rcases le_total s 2 with hs2 | hs2
  · exact (slope_mid hs hs2 le_rfl).concat (slope_high le_rfl ht2 ht)
  exact slope_high hs2 h ht

theorem slope {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 3) :
    H t - H s ≤ (3/4)*(t-s) := by
  rcases le_total t 1 with ht1 | ht1
  · exact slope_low hs h ht1
  rcases le_total s 1 with hs1 | hs1
  · exact (slope_low hs hs1 le_rfl).concat (slope_tail le_rfl ht1 ht)
  exact slope_tail hs1 h ht

/-- Rank sum of the oriented three-literal agent and its private guard. -/
def arm (x y z : ℝ) : ℝ := H (1+x-y+z) + (1-z)

def pairScore (x y a b : ℝ) : ℝ := arm x y a + arm y x b
def disagree (x y : ℝ) : ℝ := x + y - 2*x*y

theorem arm_le {x y z : ℝ} (hx : UnitBox x) (hy : UnitBox y) (hz : UnitBox z) :
    arm x y z ≤ 1 + H (1+x-y) - z/4 := by
  have h := slope (s := 1+x-y) (t := 1+x-y+z) (by linarith only [hx.1,hy.2])
    (by linarith only [hz.1]) (by linarith only [hx.2,hy.1,hz.2])
  unfold arm
  linarith only [h]

/-- The error decomposes into two nonnegative pieces when x ≤ y. -/
theorem edge_gap {x y : ℝ} (hx : UnitBox x) (hy : UnitBox y) (h : x ≤ y) :
    7/3 + disagree x y/2 - (2 + H (1+x-y) + H (1+y-x)) =
      x*(1-y) + (y-x)*(1-(y-x))^2/2 := by
  rw [low (s := 1+x-y) (by linarith only [hx.1,hy.2]) (by linarith only [h]),
    middle (s := 1+y-x) (by linarith only [h]) (by linarith only [hx.1,hy.2])]
  unfold disagree
  ring

theorem edge_envelope {x y a b : ℝ}
    (hx : UnitBox x) (hy : UnitBox y) (ha : UnitBox a) (hb : UnitBox b) :
    pairScore x y a b ≤ 7/3 + disagree x y/2 - (a+b)/4 := by
  unfold pairScore
  rcases le_total x y with h | h
  · linarith only [arm_le hx hy ha, arm_le hy hx hb, edge_gap hx hy h,
      mul_nonneg hx.1 (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1-(y-x)))]
  · linarith only [arm_le hx hy ha, arm_le hy hx hb, edge_gap hy hx h,
      mul_nonneg hy.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1-(x-y))),
      show disagree y x = disagree x y by unfold disagree; ring]

theorem endpoint_value {x y : ℝ} (hx : Endpoint x) (hy : Endpoint y) :
    pairScore x y 0 0 = 7/3 + disagree x y/2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [pairScore, arm, H, disagree, max_def]

private theorem touch_aux {x y : ℝ}
    (hx : UnitBox x) (hy : UnitBox y) (h : x ≤ y)
    (he : pairScore x y 0 0 = 7/3 + disagree x y/2) :
    Endpoint x ∧ Endpoint y := by
  have hp := edge_gap hx hy h
  unfold pairScore arm at he
  simp only [add_zero,sub_zero] at he
  have h1 := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1-(y-x)))
  have eq1 : x*(1-y) = 0 := by linarith only [hp, he, h1, h2]
  have eq2 : (y-x)*(1-(y-x))^2 = 0 := by linarith only [hp, he, h1, h2]
  rcases mul_eq_zero.mp eq2 with hd | hd
  · have e : y = x := sub_eq_zero.mp hd
    subst y
    rcases mul_eq_zero.mp eq1 with e | e
    · exact ⟨Or.inl e, Or.inl e⟩
    · exact ⟨Or.inr (sub_eq_zero.mp e).symm, Or.inr (sub_eq_zero.mp e).symm⟩
  · have d : 1-(y-x) = 0 := by
      by_contra ne
      exact pow_ne_zero 2 ne hd
    exact ⟨Or.inl (by linarith only [d,hx.1,hy.2]),
      Or.inr (by linarith only [d,hx.1,hy.2])⟩

theorem equality_forces_endpoints {x y a b : ℝ}
    (hx : UnitBox x) (hy : UnitBox y) (ha : UnitBox a) (hb : UnitBox b)
    (he : pairScore x y a b = 7/3 + disagree x y/2) :
    a = 0 ∧ b = 0 ∧ Endpoint x ∧ Endpoint y := by
  have up := edge_envelope hx hy ha hb
  have ea : a = 0 := by linarith only [he, up, ha.1, hb.1]
  have eb : b = 0 := by linarith only [he, up, ha.1, hb.1]
  subst a
  subst b
  refine ⟨rfl,rfl,?_⟩
  rcases le_total x y with h | h
  · exact touch_aux hx hy h he
  · have ec : pairScore y x 0 0 = 7/3 + disagree y x/2 := by
      rw [show pairScore y x 0 0 = pairScore x y 0 0 by unfold pairScore; ring,
        show disagree y x = disagree x y by unfold disagree; ring, he]
    exact (touch_aux hy hx h ec).symm

end BordaCut
