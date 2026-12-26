import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

open scoped RealInnerProductSpace
open Real Set
noncomputable section

/-!
# Test functions for the second Zolotarev distance

The global Taylor inequalities are equivalent to having a 1-Lipschitz gradient.
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Admissibility for the second Zolotarev distance. -/
def Test (f : E → ℝ) : Prop :=
  ∃ g : E → E, (∀ x, HasGradientAt f (g x) x) ∧ (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖)

def Taylor (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y, |f x - f y - ⟪g y, x - y⟫| ≤ ⟪x - y, x - y⟫ / 2

variable {f : E → ℝ} {g : E → E}

lemma Taylor.gradient (hf : Taylor f g) (x : E) : HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c, hc, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  rw [Real.norm_eq_abs]
  have h := hf y x
  rw [real_inner_self_eq_norm_sq] at h
  exact h.trans (by nlinarith [norm_nonneg (y-x)])

omit [CompleteSpace E] in
lemma Taylor.interpolation (hf : Taylor f g) (x y : E) :
    ⟪g x - g y, g x - g y⟫ ≤ ⟪x-y, x-y⟫ + 4 * (f y - f x) +
      2 * ⟪g x + g y, x-y⟫ := by
  let z := (1/2 : ℝ) • (x+y+(g x-g y))
  have h₁ := (abs_le.mp (hf z x)).1
  have h₂ := (abs_le.mp (hf z y)).2
  unfold z at h₁ h₂
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

lemma Taylor.test (hf : Taylor f g) : Test f := by
  refine ⟨g, hf.gradient, ?_⟩
  intro x y
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h := hf.interpolation y x
  have k := hf.interpolation x y
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_comm] at h k ⊢
  linarith only [h, k]

lemma taylor_upper (hd : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) (x y : E) :
    f x - f y - ⟪g y, x-y⟫ ≤ ⟪x-y,x-y⟫/2 := by
  let v := x - y
  let p (t : ℝ) := y + t • v
  let F (t : ℝ) := f (p t) - t * ⟪g y,v⟫ - t^2 * ⟪v,v⟫ / 2
  let G (t : ℝ) := ⟪g (p t),v⟫ - ⟪g y,v⟫ - t * ⟪v,v⟫
  have hd' (t : ℝ) : HasDerivAt F (G t) t := by
    have hp : HasDerivAt p v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add y)
    have h := ((hasGradientAt_iff_hasFDerivAt.mp (hd (p t))).comp_hasDerivAt t hp)
    rw [InnerProductSpace.toDual_apply] at h
    have h' := (h.sub ((hasDerivAt_id' t).mul_const ⟪g y,v⟫)).sub
      ((((hasDerivAt_id' t).pow 2).mul_const ⟪v,v⟫).div_const 2)
    convert h' using 1
    unfold G
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun t _ => (hd' t).continuousAt.continuousWithinAt) (fun t _ => hd' t)
  have hi := (le_abs_self ⟪g (p t)-g y, v⟫).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hl (p t) y) (norm_nonneg v)))
  rw [inner_sub_left, show p t - y = t • v by unfold p; abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht.1] at hi
  have hg : G t ≤ 0 := by
    unfold G
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [hi]
  rw [he] at hg
  have hp1 : p 1 = x := by simp [p, v]
  have hp0 : p 0 = y := by simp [p]
  unfold F at hg
  rw [hp1, hp0] at hg
  change f x - f y - ⟪g y,v⟫ ≤ ⟪v,v⟫/2
  norm_num at hg
  linarith

theorem test_iff_taylor : Test f ↔ ∃ g, Taylor f g := by
  constructor
  · rintro ⟨g,hd,hl⟩
    have hd' (x : E) : HasGradientAt (fun t => -f t) (-g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hd x)).neg
    have hl' (x y : E) : ‖-g x - -g y‖ ≤ ‖x-y‖ := by
      rw [neg_sub_neg, norm_sub_rev]
      exact hl x y
    refine ⟨g,fun x y => abs_le.mpr ⟨?_, taylor_upper hd hl x y⟩⟩
    have h := taylor_upper (g := fun x => -g x) hd' hl' x y
    simp only [inner_neg_left] at h
    linarith
  · rintro ⟨g,hg⟩
    exact hg.test

end EuclideanRange

/-!
# A quadratic test cut along a hyperplane
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma square_nonneg (x : E) : 0 ≤ ⟪x,x⟫ := by
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma truncation (s t : ℝ) :
    max s 0 ^ 2 - max t 0 ^ 2 - 2 * max t 0 * (s-t) ∈ Icc 0 ((s-t)^2) := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_left hs, max_eq_left ht]
    constructor <;> nlinarith [sq_nonneg (s-t)]
  · rw [max_eq_left hs, max_eq_right ht]
    constructor <;> nlinarith
  · rw [max_eq_right hs, max_eq_left ht]
    constructor <;> nlinarith
  · rw [max_eq_right hs, max_eq_right ht]
    constructor <;> nlinarith [sq_nonneg (s-t)]

/-- The quotient is zero for a zero normal. -/
def hinge (A : E) (c : ℝ) (x : E) : ℝ :=
  max (⟪A,x⟫ - c) 0 ^ 2 / ⟪A,A⟫ - ⟪x,x⟫ / 2

lemma hinge_scalar (A x y : E) (c : ℝ) :
    (max (⟪A,x⟫-c) 0 ^ 2 - max (⟪A,y⟫-c) 0 ^ 2 -
      2 * max (⟪A,y⟫-c) 0 * ⟪A,x-y⟫) / ⟪A,A⟫ ∈ Icc 0 ⟪x-y,x-y⟫ := by
  have ht := truncation (⟪A,x⟫-c) (⟪A,y⟫-c)
  rw [sub_sub_sub_cancel_right, ← inner_sub_right] at ht
  refine ⟨div_nonneg ht.1 (square_nonneg A), ?_⟩
  rcases (square_nonneg A).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact square_nonneg (x-y)
  apply (div_le_iff₀ hp).mpr
  apply ht.2.trans
  have h := abs_real_inner_le_norm A (x-y)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_comm, ← mul_pow]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem hinge_admissible [CompleteSpace E] (A : E) (c : ℝ) : Test (hinge A c) := by
  let g (y : E) := (2 * max (⟪A,y⟫-c) 0 / ⟪A,A⟫) • A - y
  apply Taylor.test (g := g)
  intro x y
  have he : hinge A c x - hinge A c y - ⟪g y,x-y⟫ =
      (max (⟪A,x⟫-c) 0 ^ 2 - max (⟪A,y⟫-c) 0 ^ 2 -
        2 * max (⟪A,y⟫-c) 0 * ⟪A,x-y⟫) / ⟪A,A⟫ - ⟪x-y,x-y⟫/2 := by
    unfold g hinge
    rw [inner_sub_left, real_inner_smul_left]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := hinge_scalar A x y c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EuclideanRange

/-!
# Two centered two-point laws and their couplings

The support points are -u, a u and -b v, v. Choose the directions so
that the scalar product is nonnegative. Reversing both directions
if necessary arranges a b ≥ 1.
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : ℝ
  b : ℝ
  u : E
  v : E
  ha : 0 < a
  hb : 0 < b
  hab : 1 ≤ a*b
  huv : 0 ≤ ⟪u,v⟫

namespace Pair

variable (P : Pair E)

def X (f : E → ℝ) := (P.a * f (-P.u) + f (P.a • P.u)) / (1+P.a)
def Y (f : E → ℝ) := (f (-(P.b • P.v)) + P.b * f P.v) / (1+P.b)

def V := P.a * ⟪P.u,P.u⟫
def U := P.b * ⟪P.v,P.v⟫
def H := ⟪P.u,P.v⟫
def K := P.a * P.b

lemma moments :
    P.X (fun x => ⟪x,x⟫) = P.V ∧ P.Y (fun y => ⟪y,y⟫) = P.U := by
  have ha := P.ha
  have hb := P.hb
  unfold X Y V U
  simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  constructor <;> field_simp
  ring

lemma centered (w : E) :
    P.X (fun x => ⟪w,x⟫) = 0 ∧ P.Y (fun y => ⟪w,y⟫) = 0 := by
  unfold X Y
  simp only [inner_neg_right, real_inner_smul_right]
  constructor <;> ring

/-- Masses are multiplied by the common denominator (1+a)(1+b). -/
structure Joint (i j k l : ℝ) : Prop where
  hi : 0 ≤ i
  hj : 0 ≤ j
  hk : 0 ≤ k
  hl : 0 ≤ l
  row₁ : i+j = P.a*(1+P.b)
  row₂ : k+l = 1+P.b
  col₁ : i+k = 1+P.a
  col₂ : j+l = P.b*(1+P.a)

def cost (i j k l : ℝ) :=
  (i * ‖-P.u - -(P.b • P.v)‖^2 + j * ‖-P.u - P.v‖^2 +
   k * ‖P.a • P.u - -(P.b • P.v)‖^2 + l * ‖P.a • P.u - P.v‖^2) /
   ((1+P.a)*(1+P.b))

def costs : Set ℝ := {z | ∃ i j k l, P.Joint i j k l ∧ P.cost i j k l = z}

def wSq : ℝ := sInf P.costs

lemma weights {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.Joint (P.a+t) (P.K-t) (1-t) (P.b+t) := by
  have ha := P.ha
  have hb := P.hb
  unfold K
  exact ⟨by positivity, sub_nonneg.mpr (ht'.trans P.hab), by linarith,
    by positivity, by ring, by ring, by ring, by ring⟩

lemma cost_formula (t : ℝ) :
    P.cost (P.a+t) (P.K-t) (1-t) (P.b+t) = P.V + P.U - 2*t*P.H := by
  have ha := P.ha
  have hb := P.hb
  unfold cost V U K H
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm P.u P.v]
  field_simp
  ring

theorem transport : IsLeast P.costs (P.V + P.U - 2*P.H) := by
  constructor
  · refine ⟨_,_,_,_,P.weights zero_le_one le_rfl,?_⟩
    simpa using P.cost_formula 1
  · rintro z ⟨i,j,k,l,h,rfl⟩
    have he : P.cost i j k l = P.V + P.U - 2*(1-k)*P.H := by
      have hi : i = P.a+(1-k) := by linarith only [h.col₁]
      have hj : j = P.K-(1-k) := by unfold K; linarith only [h.row₁, h.col₁]
      have hl : l = P.b+(1-k) := by linarith only [h.row₂]
      rw [hi,hj,hl]
      simpa using P.cost_formula (1-k)
    rw [he]
    have hn : 0 ≤ P.H := P.huv
    nlinarith only [mul_nonneg h.hk hn]

theorem wSq_eq : P.wSq = P.V + P.U - 2*P.H := P.transport.csInf_eq

def values [CompleteSpace E] : Set ℝ := {z | ∃ f, Test f ∧ |P.X f - P.Y f| = z}

def zeta [CompleteSpace E] : ℝ := sSup P.values

/-- A common spread with scalar cross moment t. -/
structure Plan where
  t : ℝ
  r : ℝ
  s : ℝ
  A : E
  B : E
  ht : 0 ≤ t
  ht' : t ≤ 1
  ar : P.a*r = t
  bs : P.b*s = t
  first : P.u = A + r • B
  second : P.v = B + s • A

end Pair
end EuclideanRange

/-!
# An upper bound from a common spread
-/

namespace EuclideanRange.Pair.Plan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {P : Pair E} (Q : P.Plan)

def score : ℝ :=
  ((P.a - Q.s * Q.t) * ⟪Q.A,Q.A⟫ + (P.b - Q.r * Q.t) * ⟪Q.B,Q.B⟫) / 2

def gapBound (r s aa bb x y g k : ℝ) :=
  -(y-r*x)*g + (x-s*y)*k + ((x-s*y)^2 * aa + (y-r*x)^2 * bb)/2

lemma pointwise {f : E → ℝ} {g : E → E} (hf : Taylor f g) (x y : ℝ) :
    f (x • P.u) - f (y • P.v) ≤ gapBound Q.r Q.s ⟪Q.A,Q.A⟫ ⟪Q.B,Q.B⟫ x y
      ⟪g (x • P.u), Q.B⟫ ⟪g (y • P.v), Q.A⟫ := by
  let z := x • Q.A + y • Q.B
  have h₁ := (abs_le.mp (hf z (x • P.u))).1
  have h₂ := (abs_le.mp (hf z (y • P.v))).2
  have e₁ : z - x • P.u = (y-Q.r*x) • Q.B := by
    unfold z
    rw [Q.first]
    module
  have e₂ : z - y • P.v = (x-Q.s*y) • Q.A := by
    unfold z
    rw [Q.second]
    module
  rw [e₁,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right] at h₁
  rw [e₂,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right] at h₂
  unfold gapBound
  linarith only [h₁,h₂]

lemma sum_identity (a b t r s aa bb g₁ g₂ k₁ k₂ : ℝ) (ar : a*r = t) (bs : b*s = t) :
    (a+t) * gapBound r s aa bb (-1) (-b) g₁ k₁ +
    (a*b-t) * gapBound r s aa bb (-1) 1 g₁ k₂ +
    (1-t) * gapBound r s aa bb a (-b) g₂ k₁ +
    (b+t) * gapBound r s aa bb a 1 g₂ k₂ =
      ((1+a)*(1+b)) * (((a-s*t)*aa + (b-r*t)*bb)/2) := by
  unfold gapBound
  linear_combination
    ((1+a)*(1+b)*r*bb/2 - (1+b)*(g₁-g₂)) * ar +
    ((1+a)*(1+b)*s*aa/2 + (1+a)*(k₁-k₂)) * bs

lemma average {a b t x₁ x₂ y₁ y₂ z₁ z₂ z₃ z₄ c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 ≤ a*b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : x₁-y₁ ≤ z₁) (h₂ : x₁-y₂ ≤ z₂) (h₃ : x₂-y₁ ≤ z₃) (h₄ : x₂-y₂ ≤ z₄)
    (he : (a+t)*z₁ + (a*b-t)*z₂ + (1-t)*z₃ + (b+t)*z₄ = (1+a)*(1+b)*c) :
    (a*x₁+x₂)/(1+a) - (y₁+b*y₂)/(1+b) ≤ c := by
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a+t by positivity)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (ht'.trans hab))
  have h₃' := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht')
  have h₄' := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ b+t by positivity)
  field_simp
  linarith only [h₁',h₂',h₃',h₄',he]

lemma upper_taylor {f : E → ℝ} {g : E → E} (hf : Taylor f g) :
    P.X f - P.Y f ≤ Q.score := by
  have h₁ := Q.pointwise hf (-1) (-P.b)
  have h₂ := Q.pointwise hf (-1) 1
  have h₃ := Q.pointwise hf P.a (-P.b)
  have h₄ := Q.pointwise hf P.a 1
  simp only [one_smul, neg_smul] at h₁ h₂ h₃ h₄
  exact average P.ha P.hb P.hab Q.ht Q.ht' h₁ h₂ h₃ h₄
    (sum_identity _ _ _ _ _ _ _ _ _ _ _ Q.ar Q.bs)

theorem upper [CompleteSpace E] {f : E → ℝ} (hf : Test f) :
    |P.X f - P.Y f| ≤ Q.score := by
  obtain ⟨g,hg⟩ := test_iff_taylor.mp hf
  have hn : Taylor (fun x => -f x) (fun x => -g x) := by
    intro x y
    rw [inner_neg_left, show -f x - -f y - -⟪g y,x-y⟫ =
      -(f x - f y - ⟪g y,x-y⟫) by ring, abs_neg]
    exact hg x y
  have hl := Q.upper_taylor hn
  apply abs_le.mpr
  refine ⟨?_, Q.upper_taylor hg⟩
  unfold X Y at hl ⊢
  simp only [mul_neg, ← neg_add, neg_div] at hl
  linarith only [hl]

end EuclideanRange.Pair.Plan

/-!
# Complementarity and a sharp test
-/

namespace EuclideanRange.Pair.Plan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {P : Pair E} (Q : P.Plan)

def Contact : Prop := 0 ≤ ⟪Q.A,Q.B⟫ ∧ (1-Q.t)*⟪Q.A,Q.B⟫ = 0

def offset := ⟪Q.A,Q.B⟫ - ⟪Q.A,Q.A⟫
def f := hinge Q.A Q.offset

lemma hinge_value {A x : E} {c m : ℝ} (he : max (⟪A,x⟫-c) 0 = m * ⟪A,A⟫) :
    hinge A c x = m^2 * ⟪A,A⟫ - ⟪x,x⟫/2 := by
  unfold hinge
  rw [he]
  by_cases h : ⟪A,A⟫ = 0
  · simp [h]
  · field_simp

lemma first_lo (hc : Q.Contact) : Q.f (-P.u) = -⟪P.u,P.u⟫/2 := by
  have hr : 0 ≤ Q.r := nonneg_of_mul_nonneg_right (Q.ar.symm ▸ Q.ht : 0 ≤ P.a*Q.r) P.ha
  have hh : ⟪Q.A,-P.u⟫ - Q.offset ≤ 0 := by
    unfold offset
    rw [Q.first, inner_neg_right, inner_add_right, real_inner_smul_right]
    linarith only [hc.1, mul_nonneg hr hc.1]
  unfold f
  rw [hinge_value (m := 0) (by rw [max_eq_right hh,zero_mul]), inner_neg_left, inner_neg_right]
  ring

lemma first_hi (hc : Q.Contact) :
    Q.f (P.a • P.u) = (1+P.a)^2*⟪Q.A,Q.A⟫ - P.a^2*⟪P.u,P.u⟫/2 := by
  have hh : ⟪Q.A,P.a • P.u⟫ - Q.offset = (1+P.a)*⟪Q.A,Q.A⟫ := by
    unfold offset
    rw [Q.first, real_inner_smul_right, inner_add_right, real_inner_smul_right]
    linear_combination ⟪Q.A,Q.B⟫ * Q.ar - hc.2
  have ha := P.ha
  have hn := square_nonneg Q.A
  unfold f
  rw [hinge_value (m := 1+P.a) (by rw [hh, max_eq_left (by positivity)]),
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma second_lo (hc : Q.Contact) :
    Q.f (-(P.b • P.v)) = (1-Q.t)^2 * ⟪Q.A,Q.A⟫ - P.b^2*⟪P.v,P.v⟫/2 := by
  have hh : ⟪Q.A,-(P.b • P.v)⟫ - Q.offset =
      (1-Q.t)*⟪Q.A,Q.A⟫ - (1+P.b)*⟪Q.A,Q.B⟫ := by
    unfold offset
    rw [Q.second, inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_smul_right]
    linear_combination -⟪Q.A,Q.A⟫ * Q.bs
  have hm : max (⟪Q.A,-(P.b • P.v)⟫ - Q.offset) 0 = (1-Q.t)*⟪Q.A,Q.A⟫ := by
    rw [hh]
    rcases mul_eq_zero.mp hc.2 with hz|hz
    · have h := mul_nonneg (add_nonneg zero_le_one P.hb.le) hc.1
      rw [hz,zero_mul,max_eq_right (by linarith)]
    · rw [hz, mul_zero,sub_zero,max_eq_left
        (mul_nonneg (sub_nonneg.mpr Q.ht') (square_nonneg _))]
  unfold f
  rw [hinge_value hm, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  ring

lemma second_hi : Q.f P.v = (1+Q.s)^2 * ⟪Q.A,Q.A⟫ - ⟪P.v,P.v⟫/2 := by
  have hs : 0 ≤ Q.s := nonneg_of_mul_nonneg_right (Q.bs.symm ▸ Q.ht : 0 ≤ P.b*Q.s) P.hb
  have hh : ⟪Q.A,P.v⟫ - Q.offset = (1+Q.s)*⟪Q.A,Q.A⟫ := by
    unfold offset
    rw [Q.second, inner_add_right, real_inner_smul_right]
    ring
  have hn := square_nonneg Q.A
  exact hinge_value (by rw [hh, max_eq_left (by positivity)])

lemma balance :
    P.V - P.U = (P.a - Q.s*Q.t)*⟪Q.A,Q.A⟫ - (P.b - Q.r*Q.t)*⟪Q.B,Q.B⟫ := by
  unfold V U
  rw [Q.first,Q.second]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Q.A Q.B]
  linear_combination (2*⟪Q.A,Q.B⟫ + Q.r*⟪Q.B,Q.B⟫) * Q.ar -
    (2*⟪Q.A,Q.B⟫ + Q.s*⟪Q.A,Q.A⟫) * Q.bs

lemma exact_gap (hc : Q.Contact) : P.X Q.f - P.Y Q.f = Q.score := by
  have ha := P.ha
  have hb := P.hb
  have hx : P.X Q.f = (1+P.a)*⟪Q.A,Q.A⟫ - P.V/2 := by
    unfold X V
    rw [Q.first_lo hc,Q.first_hi hc]
    field_simp
    ring
  have hy : P.Y Q.f = (1+Q.s*Q.t)*⟪Q.A,Q.A⟫ - P.U/2 := by
    unfold Y U
    rw [Q.second_lo hc,Q.second_hi,← Q.bs]
    field_simp
    ring
  rw [hx,hy]
  unfold score
  linarith only [Q.balance]

theorem sharp [CompleteSpace E] (hc : Q.Contact) : IsGreatest P.values Q.score := by
  have hf : Test Q.f := hinge_admissible Q.A Q.offset
  constructor
  · refine ⟨Q.f,hf, le_antisymm (Q.upper hf) ?_⟩
    exact Q.exact_gap hc ▸ le_abs_self (P.X Q.f - P.Y Q.f)
  · rintro z ⟨f,hf',rfl⟩
    exact Q.upper hf'

theorem equality [CompleteSpace E] (hc : Q.Contact) : P.zeta = Q.score :=
  (Q.sharp hc).csSup_eq

end EuclideanRange.Pair.Plan

/-!
# The scalar stationarity equation
-/

namespace EuclideanRange.Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (P : Pair E)

lemma K_pos : 0 < P.K := zero_lt_one.trans_le P.hab

lemma solve {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : t^2 < P.K) :
    ∃ Q : P.Plan, Q.t = t := by
  have ha := P.ha
  have hb := P.hb
  unfold K at hp
  let d := P.a * P.b - t^2
  have hd : 0 < d := sub_pos.mpr hp
  let A := (P.a*P.b/d) • P.u - (P.b*t/d) • P.v
  let B := (P.a*P.b/d) • P.v - (P.a*t/d) • P.u
  have hu : P.u = A + (t/P.a) • B := by
    unfold A B
    match_scalars
    all_goals field_simp
    all_goals dsimp [d]; ring
  have hv : P.v = B + (t/P.b) • A := by
    unfold A B
    match_scalars
    all_goals field_simp
    all_goals dsimp [d]; ring
  exact ⟨⟨t,t/P.a,t/P.b,A,B,ht,ht',by field_simp,by field_simp,hu,hv⟩,rfl⟩

namespace Plan
variable {P} (Q : P.Plan)

lemma substitutions : Q.r = Q.t/P.a ∧ Q.s = Q.t/P.b := by
  exact ⟨(eq_div_iff P.ha.ne').mpr (by rw [mul_comm,Q.ar]),
    (eq_div_iff P.hb.ne').mpr (by rw [mul_comm,Q.bs])⟩

lemma normal_product :
    (P.K-Q.t^2)^2 * ⟪Q.A,Q.B⟫ =
      P.K * ((P.K + Q.t^2)*P.H - (P.V+P.U)*Q.t) := by
  have ha := P.ha
  have hb := P.hb
  unfold K H V U
  rw [Q.first,Q.second,Q.substitutions.1,Q.substitutions.2]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Q.A Q.B]
  field_simp
  ring

lemma score_identity :
    (P.K-Q.t^2) * (Q.score + (P.V+P.U)/2) = P.K * (P.V+P.U-2*Q.t*P.H) := by
  have ha := P.ha
  have hb := P.hb
  unfold score K H V U
  rw [Q.first,Q.second,Q.substitutions.1,Q.substitutions.2]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm Q.A Q.B]
  field_simp
  ring

end Plan

theorem stationarity [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hp : t^2 < P.K)
    (hn : 0 ≤ (P.K+t^2)*P.H - (P.V+P.U)*t)
    (hz : (1-t)*((P.K+t^2)*P.H - (P.V+P.U)*t) = 0) :
    P.zeta + (P.V+P.U)/2 = P.K * (P.V+P.U-2*t*P.H) / (P.K-t^2) := by
  obtain ⟨Q,rfl⟩ := P.solve ht ht' hp
  have hd := sq_pos_of_pos (sub_pos.mpr hp)
  have hc : Q.Contact := by
    constructor
    · apply nonneg_of_mul_nonneg_right _ hd
      rw [Q.normal_product]
      exact mul_nonneg P.K_pos.le hn
    · apply mul_left_cancel₀ hd.ne'
      rw [mul_zero, mul_left_comm, Q.normal_product, mul_left_comm, hz, mul_zero]
  rw [Q.equality hc]
  exact (eq_div_iff (sub_pos.mpr hp).ne').mpr (by rw [mul_comm,Q.score_identity])

end EuclideanRange.Pair

/-!
# Explicit second Zolotarev distance between two centered two-point laws
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def value (S h K : ℝ) : ℝ :=
  if S ≤ (K+1)*h then K*(S-2*h)/(K-1) - S/2 else √(S^2-4*K*h^2)/2

lemma small_root {S h K : ℝ} (hk : 1 ≤ K) (hh : 0 < h) (hs : 2*h < S)
    (hlt : (K+1)*h < S) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (K+t^2)*h - S*t = 0 ∧
      K*(S-2*t*h)/(K-t^2) = S/2 + √(S^2-4*K*h^2)/2 := by
  let d := √(S^2-4*K*h^2)
  have hk' : 0 < K := by linarith
  have h₀ : (S-2*h)^2 < S^2-4*K*h^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) hh]
  have hd : d^2 = S^2 - 4*K*h^2 :=
    sq_sqrt ((sq_nonneg _).trans h₀.le)
  have hd' : 0 ≤ d := sqrt_nonneg _
  have hd1 : S-2*h < d := by nlinarith
  have hd2 : d ≤ S := by nlinarith [mul_pos hk' (sq_pos_of_pos hh)]
  let t := (S-d)/(2*h)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd2) (by positivity)
  have hu : t < 1 := (div_lt_iff₀ (by positivity : 0 < 2*h)).mpr (by linarith)
  have he : (K+t^2)*h - S*t = 0 := by
    dsimp [t]
    field_simp
    nlinarith only [hd]
  have hp : t^2 < K := by nlinarith
  refine ⟨t,ht,hu,he,?_⟩
  have hr : S/2 + d/2 = S-t*h := by unfold t; field_simp; ring
  rw [hr]
  apply (div_eq_iff (sub_pos.mpr hp).ne').mpr
  linear_combination -t * he

namespace Pair

variable (P : Pair E) [CompleteSpace E]

theorem orthogonal (hh : P.H = 0) : P.zeta = (P.V+P.U)/2 := by
  have hp : (0:ℝ)^2 < P.K := by simpa using P.K_pos
  have he := P.stationarity le_rfl zero_le_one hp (by simp [hh]) (by simp [hh])
  have hk := P.K_pos
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, zero_mul] at he
  rw [mul_div_cancel_left₀ _ hk.ne'] at he
  linarith

theorem binary_formula (hh : 0 < P.H) (hs : 2*P.H < P.V + P.U) :
    P.zeta = value (P.V+P.U) P.H P.K := by
  have hk : 1 ≤ P.K := P.hab
  unfold value
  split
  next h =>
    have hp : (1:ℝ)^2 < P.K := by nlinarith
    have he := P.stationarity zero_le_one le_rfl hp (by nlinarith) (by simp)
    rw [one_pow,mul_one] at he
    linarith
  next h =>
    obtain ⟨t,hr,hr',he,hv⟩ := small_root hk hh hs (lt_of_not_ge h)
    have hp : t^2 < P.K := by nlinarith
    have hf := P.stationarity hr hr'.le hp he.ge (by rw [he,mul_zero])
    rw [hv] at hf
    linarith

end Pair
end EuclideanRange

#print axioms EuclideanRange.test_iff_taylor
#print axioms EuclideanRange.hinge_admissible
#print axioms EuclideanRange.Pair.moments
#print axioms EuclideanRange.Pair.centered
#print axioms EuclideanRange.Pair.transport
#print axioms EuclideanRange.Pair.Plan.sharp
#print axioms EuclideanRange.Pair.stationarity
#print axioms EuclideanRange.Pair.orthogonal
#print axioms EuclideanRange.Pair.binary_formula
