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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.UrysohnsLemma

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

omit [CompleteSpace E] in
lemma Taylor.contraction (hf : Taylor f g) (x y : E) : ‖g x - g y‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h := hf.interpolation y x
  have k := hf.interpolation x y
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_comm] at h k ⊢
  linarith only [h,k]

lemma Taylor.test (hf : Taylor f g) : Test f := ⟨g,hf.gradient,hf.contraction⟩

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

/-!
# The dependence on the product of odds
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {S h J K : ℝ}

lemma value_join (hh : 0 < h) (hs : 2*h < S) (he : S = (K+1)*h) :
    K*(S-2*h)/(K-1) - S/2 = √(S^2-4*K*h^2)/2 := by
  have hp : 1 < K := by nlinarith
  rw [show S^2-4*K*h^2 = (S-2*h)^2 by rw [he];ring,
    sqrt_sq (sub_nonneg.mpr hs.le)]
  have hd := sub_pos.mpr hp
  field_simp
  rw [he]
  ring

theorem value_continuous (hh : 0 < h) (hs : 2*h < S) : Continuous (value S h) := by
  unfold value
  refine continuous_if_le (f := fun _ : ℝ => S) (g := fun k => (k+1)*h)
    continuous_const (by fun_prop) ?_ ?_ (fun _ he => value_join hh hs he)
  · apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro k hk
    change S ≤ (k+1)*h at hk
    have : 1 < k := by nlinarith
    exact sub_ne_zero.mpr this.ne'
  · exact (show Continuous (fun k => √(S^2-4*k*h^2)/2) by fun_prop).continuousOn

lemma value_before (hh : 0 < h) (hs : 2*h < S) (hk : (K+1)*h < S) :
    S/2 - h < √(S^2-4*K*h^2)/2 := by
  have ht : (S-2*h)^2 < S^2-4*K*h^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hk) hh]
  have hq := sqrt_lt_sqrt (sq_nonneg _) ht
  rw [sqrt_sq (sub_nonneg.mpr hs.le)] at hq
  linarith

lemma value_after (hh : 0 < h) (hs : 2*h < S) (hk : S ≤ (K+1)*h) :
    K*(S-2*h)/(K-1)-S/2 ≤ S/2-h := by
  have hp : 1 < K := by nlinarith
  rw [sub_le_iff_le_add, div_le_iff₀ (sub_pos.mpr hp)]
  linarith

theorem value_strict (hh : 0 < h) (hs : 2*h < S) : StrictAnti (value S h) := by
  intro j k hj
  unfold value
  split
  next hk =>
    split
    next hj' =>
      have hp : 1 < j := by nlinarith
      rw [sub_lt_sub_iff_right, div_lt_div_iff₀ (sub_pos.mpr (hp.trans hj)) (sub_pos.mpr hp)]
      nlinarith only [mul_pos (sub_pos.mpr hj) (sub_pos.mpr hs)]
    next hj' =>
      exact (value_after hh hs hk).trans_lt (value_before hh hs (lt_of_not_ge hj'))
  next hk =>
    split
    next hj' => nlinarith
    next hj' =>
      have ht : (S-2*h)^2 < S^2-4*k*h^2 := by
        nlinarith only [mul_pos (sub_pos.mpr (lt_of_not_ge hk)) hh]
      apply div_lt_div_of_pos_right _ (by norm_num)
      apply sqrt_lt_sqrt ((sq_nonneg _).trans ht.le)
      nlinarith only [mul_pos (sub_pos.mpr hj) (sq_pos_of_pos hh)]

theorem value_image (hh : 0 < h) (hs : 2*h < S) (hk : 1 ≤ K) :
    value S h '' Icc 1 K = Icc (value S h K) (value S h 1) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc' hk
    (value_continuous hh hs).continuousOn)
  rintro _ ⟨k,hk',rfl⟩
  exact ⟨(value_strict hh hs).antitone hk'.2, (value_strict hh hs).antitone hk'.1⟩

end EuclideanRange

/-!
# Endpoints at fixed second moments and optimal cross moment
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lower (V U h : ℝ) :=
  if h < min V U then (V+U-2*h)*(V*U)/(V*U-h^2) - (V+U)/2 else |V-U|/2

def upper (V U h : ℝ) := √((V+U)^2-4*h^2)/2

structure Interior (V U h : ℝ) : Prop where
  hv : 0 < V
  hu : 0 < U
  hh : 0 < h
  hi : h^2 < V*U

namespace Interior
variable {V U h : ℝ} (d : Interior V U h)
include d

lemma cost_pos : 2*h < V+U := by
  have hp := add_pos d.hv d.hu
  nlinarith only [hp,d.hh,d.hi,sq_nonneg (V-U)]

lemma length : 1 < V*U/h^2 := (one_lt_div (sq_pos_of_pos d.hh)).mpr d.hi

lemma start : value (V+U) h 1 = upper V U h := by
  unfold value upper
  rw [if_neg (by linarith only [d.cost_pos] : ¬V+U ≤ (1+1)*h), mul_one]

lemma finish : value (V+U) h (V*U/h^2) = lower V U h := by
  have hh := d.hh
  have hp := d.hi
  have he : (V*U/h^2+1)*h - (V+U) = (V-h)*(U-h)/h := by
    field_simp
    ring
  unfold lower value
  by_cases hm : h < min V U
  · have hq := div_pos (mul_pos (sub_pos.mpr (lt_min_iff.mp hm).1)
      (sub_pos.mpr (lt_min_iff.mp hm).2)) hh
    rw [← he] at hq
    rw [if_pos hm, if_pos (sub_pos.mp hq).le]
    have hd := sub_pos.mpr d.length
    have hk := sub_pos.mpr d.hi
    field_simp
  · rw [if_neg hm]
    have hq : (V-h)*(U-h) ≤ 0 := by
      rw [not_lt, min_le_iff] at hm
      rcases hm with hm|hm
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith only [d.cost_pos,hm])
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [d.cost_pos,hm]) (by linarith)
    have hj : (V*U/h^2+1)*h ≤ V+U :=
      sub_nonpos.mp (he.trans_le (div_nonpos_of_nonpos_of_nonneg hq hh.le))
    have hr : (V+U)^2-4*(V*U/h^2)*h^2 = (V-U)^2 := by field_simp;ring
    split
    next ht => rw [value_join hh d.cost_pos (le_antisymm ht hj), hr, sqrt_sq_eq_abs]
    next => rw [hr, sqrt_sq_eq_abs]

theorem scalar_interval :
    value (V+U) h '' Icc 1 (V*U/h^2) = Icc (lower V U h) (upper V U h) := by
  rw [value_image d.hh d.cost_pos d.length.le,d.start,d.finish]

theorem strict : lower V U h < upper V U h := by
  rw [← d.start,← d.finish]
  exact value_strict d.hh d.cost_pos d.length

end Interior
end EuclideanRange

/-!
# Choosing the support direction
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {V U h a b K : ℝ} {u w : E}

lemma inner_square (x y : E) : ⟪x,y⟫^2 ≤ ⟪x,x⟫*⟪y,y⟫ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm x y).trans (le_abs_self _))

lemma orthogonal_choice (hu : 0 < ⟪u,u⟫) (hw : ⟪w,w⟫ = 1) (ho : ⟪u,w⟫ = 0)
    {M : ℝ} (hM : h^2 ≤ ⟪u,u⟫ * M) :
    ∃ v : E, ⟪u,v⟫ = h ∧ ⟪v,v⟫ = M := by
  let c := h/⟪u,u⟫
  let y := √(M-h^2/⟪u,u⟫)
  have hy : y^2 = M-h^2/⟪u,u⟫ :=
    sq_sqrt (sub_nonneg.mpr ((div_le_iff₀ hu).mpr (by rw [mul_comm];exact hM)))
  refine ⟨c • u + y • w,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ho]
    unfold c
    field_simp
    ring
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u w,ho,hw]
    calc
      _ = c^2 * ⟪u,u⟫ + y^2 := by ring
      _ = M := by rw [hy];unfold c;field_simp;ring

lemma direction (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V)
    (hw : ⟪w,w⟫ = 1) (ho : ⟪u,w⟫ = 0) (hk : K ∈ Icc 1 (V*U/h^2)) :
    ∃ P : Pair E, P.a = a ∧ P.u = u ∧ P.V = V ∧ P.U = U ∧ P.H = h ∧ P.K = K := by
  let b := K/a
  have hb : 0 < b := div_pos (zero_lt_one.trans_le hk.1) ha
  have hab : a*b = K := by unfold b;field_simp
  have hv' : 0 < ⟪u,u⟫ := pos_of_mul_pos_right (hv.symm ▸ d.hv : 0 < a*⟪u,u⟫) ha.le
  have hm : h^2 ≤ ⟪u,u⟫ * (U/b) := by
    have he := (le_div_iff₀ (sq_pos_of_pos d.hh)).mp hk.2
    rw [← hab, ← hv] at he
    rw [← mul_div_assoc,le_div_iff₀ hb]
    apply le_of_mul_le_mul_left _ ha
    linarith only [he]
  obtain ⟨v,h₀,h₁⟩ := orthogonal_choice hv' hw ho hm
  let P : Pair E := ⟨a,b,u,v,ha,hb,hab.symm ▸ hk.1,h₀.symm ▸ d.hh.le⟩
  refine ⟨P,rfl,rfl,hv,?_,h₀,hab⟩
  change b * ⟪v,v⟫ = U
  rw [h₁]
  field_simp

namespace Pair

variable (P : Pair E)

lemma parameter_bound : P.K * P.H^2 ≤ P.V*P.U := by
  have h := mul_le_mul_of_nonneg_left (inner_square P.u P.v) P.K_pos.le
  unfold K at h
  unfold V U H K
  linarith only [h]

lemma parameter_mem (hh : 0 < P.H) : P.K ∈ Icc 1 (P.V*P.U/P.H^2) :=
  ⟨P.hab, (le_div_iff₀ (sq_pos_of_pos hh)).mpr P.parameter_bound⟩

theorem bounds [CompleteSpace E] (d : Interior P.V P.U P.H) :
    P.zeta ∈ Icc (lower P.V P.U P.H) (upper P.V P.U P.H) := by
  rw [P.binary_formula d.hh d.cost_pos,← d.scalar_interval]
  exact mem_image_of_mem _ (P.parameter_mem d.hh)

end Pair
end EuclideanRange

/-!
# Fixed first law, prescribed second moments and prescribed transport cost
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module Submodule

lemma orthogonal_unit [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E)
    {u : E} (hu : u ≠ 0) : ∃ w : E, ⟪w,w⟫ = 1 ∧ ⟪u,w⟫ = 0 := by
  let L := Submodule.span ℝ ({u} : Set E)
  have h1 : finrank ℝ L = 1 := finrank_span_singleton hu
  have h2 := L.finrank_add_finrank_orthogonal
  have hp : 0 < finrank ℝ Lᗮ := by omega
  obtain ⟨w, hw⟩ := finrank_pos_iff_exists_ne_zero.mp hp
  have hn : 0 < ‖(w:E)‖ := norm_pos_iff.mpr (fun h => hw (Submodule.coe_eq_zero.mp h))
  have ho : ⟪u,(w:E)⟫ = 0 := (L.mem_orthogonal _).mp w.property u (mem_span_singleton_self _)
  refine ⟨‖(w:E)‖⁻¹ • (w:E), ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne', one_pow]
  · rw [real_inner_smul_right, ho, mul_zero]

variable [CompleteSpace E]

/-- Fix the law by its expectations on all functions. Only two values are read. -/
def law (a : ℝ) (u : E) (f : E → ℝ) := (a*f (-u)+f (a • u))/(1+a)

def fibre (a : ℝ) (u : E) (V U h : ℝ) : Set ℝ :=
  {z | ∃ P : Pair E, P.X = law a u ∧ P.V = V ∧ P.U = U ∧
    P.wSq = V+U-2*h ∧ P.zeta = z}

theorem with_direction {V U h a : ℝ} {u w : E}
    (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V)
    (hw : ⟪w,w⟫ = 1) (ho : ⟪u,w⟫ = 0) :
    fibre a u V U h = Icc (lower V U h) (upper V U h) := by
  apply Set.Subset.antisymm
  · rintro z ⟨P,_,hV,hU,he,rfl⟩
    rw [P.wSq_eq,hV,hU] at he
    have hH : P.H = h := by linarith only [he]
    rw [← hV,← hU,← hH] at d ⊢
    exact P.bounds d
  · rw [← d.scalar_interval]
    rintro z ⟨k,hk,rfl⟩
    obtain ⟨P,h₁,h₂,hV,hU,hH,hK⟩ := direction d ha hv hw ho hk
    refine ⟨P,?_,hV,hU,?_,?_⟩
    · unfold Pair.X law
      rw [h₁,h₂]
    · rw [P.wSq_eq,hV,hU,hH]
    · rw [P.binary_formula (hH.symm ▸ d.hh) (by rw [hH,hV,hU];exact d.cost_pos),
        hV,hU,hH,hK]

theorem fixed_binary_range [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E)
    {V U h a : ℝ} {u : E} (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V) :
    fibre a u V U h = Icc (lower V U h) (upper V U h) := by
  have hu : u ≠ 0 := by
    intro he
    have h := d.hv
    rw [← hv,he,inner_zero_left,mul_zero] at h
    exact lt_irrefl _ h
  obtain ⟨w, hw, ho⟩ := orthogonal_unit hd hu
  exact with_direction d ha hv hw ho

namespace Pair
variable (P : Pair E)

theorem endpoint_upper (d : Interior P.V P.U P.H) :
    P.zeta = EuclideanRange.upper P.V P.U P.H ↔ P.K = 1 := by
  rw [P.binary_formula d.hh d.cost_pos, ← d.start]
  exact (value_strict d.hh d.cost_pos).injective.eq_iff

theorem endpoint_lower (d : Interior P.V P.U P.H) :
    P.zeta = lower P.V P.U P.H ↔ P.K * P.H^2 = P.V*P.U := by
  rw [P.binary_formula d.hh d.cost_pos, ← d.finish,
    (value_strict d.hh d.cost_pos).injective.eq_iff, eq_div_iff (sq_pos_of_pos d.hh).ne']

theorem unique_parameter {Q : Pair E} (d : Interior P.V P.U P.H)
    (hv : Q.V = P.V) (hu : Q.U = P.U) (hc : Q.wSq = P.wSq) :
    Q.zeta = P.zeta ↔ Q.K = P.K := by
  rw [P.wSq_eq,Q.wSq_eq,hv,hu] at hc
  have hh : Q.H = P.H := by linarith only [hc]
  rw [P.binary_formula d.hh d.cost_pos,
    Q.binary_formula (hh.symm ▸ d.hh) (by rw [hh,hv,hu];exact d.cost_pos),hv,hu,hh]
  exact (value_strict d.hh d.cost_pos).injective.eq_iff

end Pair
end EuclideanRange

/-!
# A test obtained from a quadratic envelope
-/

namespace EuclideanRange.Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (F : E → ℝ) (x w : E) := ⟪x-w,x-w⟫ + F w

variable {F : E → ℝ}

theorem attain [FiniteDimensional ℝ E] (hf : ConvexOn ℝ univ F)
    (hb : ∃ c, ∀ w, c ≤ F w) (x : E) : ∃ u, ∀ w, energy F x u ≤ energy F x w := by
  obtain ⟨c,hc⟩ := hb
  let r := √(F x-c)
  have hr : 0 ≤ r := sqrt_nonneg _
  have h0 := Metric.mem_closedBall_self (x := x) hr
  have hcon : Continuous F := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hcont : Continuous (energy F x) := by unfold energy;fun_prop
  obtain ⟨u,_,hu⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,h0⟩ hcont.continuousOn
  refine ⟨u,fun w => ?_⟩
  by_cases h : w ∈ Metric.closedBall x r
  · exact hu h
  apply (hu h0).trans
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,not_le] at h
  have hs := (sq_le_sq₀ hr (norm_nonneg _)).mpr h.le
  rw [show r^2 = F x-c from sq_sqrt (sub_nonneg.mpr (hc x))] at hs
  simp only [energy,sub_self,inner_zero_left,real_inner_self_eq_norm_sq]
  linarith only [hs,hc w]

lemma small_positive {a b c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ b+t*c) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := min 1 (ε/(c+1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht' : t*(c+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < c+1)).mp (min_le_right _ _)
  linarith only [hh t ht (min_le_left _ _),ht,ht']

lemma support {x u : E} (hf : ConvexOn ℝ univ F)
    (hu : ∀ w, energy F x u ≤ energy F x w) (v : E) :
    2*⟪x-u,v-u⟫ ≤ F v - F u := by
  apply small_positive (square_nonneg (v-u))
  intro t ht ht'
  have h1 := hu ((1-t) • u + t • v)
  have h2 := hf.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr ht') ht.le (by ring)
  rw [smul_eq_mul,smul_eq_mul] at h2
  apply le_of_mul_le_mul_left _ ht
  unfold energy at h1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm] at h1 ⊢
  linarith only [h1,h2]

def envelope (F : E → ℝ) (p : E → E) (x : E) := ⟪x,x⟫/2 - energy F x (p x)

lemma envelope_taylor {p : E → E} (hf : ConvexOn ℝ univ F)
    (hp : ∀ x w, energy F x (p x) ≤ energy F x w) :
    Taylor (envelope F p) (fun x => (2:ℝ) • p x - x) := by
  intro x y
  have h₁ := hp x (p y)
  have h₂ := support hf (hp y) (p x)
  have h₃ := square_nonneg (x-p x-(y-p y))
  unfold envelope
  unfold energy at h₁ ⊢
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_comm] at h₁ h₂ h₃ ⊢
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂,h₃]⟩

end EuclideanRange.Potential

/-!
# Separation of a dual pair by a smooth test
-/

namespace EuclideanRange.Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Feasible (a b : E → ℝ) : Prop := ∀ x y, ⟪x,y⟫ ≤ a x + b y

def plane (r s : ℝ) (b : E → ℝ) (y w : E) := 2*s*⟪w,y⟫ - 2*r*s*b y

def conjugate (r s : ℝ) (b : E → ℝ) (w : E) := ⨆ y, plane r s b y w

variable {a b : E → ℝ} {r s : ℝ}

lemma scaled (h : Feasible a b) (hr : 0 < r) (hs : 0 < s) (x y : E) :
    plane r s b y (r • x) ≤ 2*r*s*a x := by
  unfold plane
  rw [real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (h x y) (show 0 ≤ 2*r*s by positivity)]

lemma majorant (h : Feasible a b) (hr : 0 < r) (hs : 0 < s) (w y : E) :
    plane r s b y w ≤ conjugate r s b w := by
  apply le_ciSup (f := fun y => plane r s b y w) _ y
  refine ⟨2*r*s*a (r⁻¹ • w),?_⟩
  rintro _ ⟨v,rfl⟩
  simpa only [smul_inv_smul₀ hr.ne'] using scaled h hr hs (r⁻¹ • w) v

lemma convex (h : Feasible a b) (hr : 0 < r) (hs : 0 < s) :
    ConvexOn ℝ univ (conjugate r s b) := by
  refine ⟨convex_univ,?_⟩
  intro w _ u _ p q hp hq he
  apply ciSup_le
  intro y
  rw [smul_eq_mul,smul_eq_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (majorant h hr hs w y) hp)
    (mul_le_mul_of_nonneg_left (majorant h hr hs u y) hq))
  apply le_of_eq
  unfold plane
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linear_combination 2*r*s*b y * he

/-- A global test separating the two dual potentials after arbitrary positive scalings. -/
theorem separation [FiniteDimensional ℝ E] [CompleteSpace E]
    (h : Feasible a b) (hr : 0 < r) (hs : 0 < s) :
    ∃ f : E → ℝ, Test f ∧
      (∀ x, (2*r-r^2-1/2)*⟪x,x⟫ - 2*r*s*a x ≤ f x) ∧
      (∀ y, f y ≤ (1/2-2*s+s^2)*⟪y,y⟫ + 2*r*s*b y) := by
  let F := conjugate r s b
  have hf : ConvexOn ℝ univ F := convex h hr hs
  have hb : ∃ c, ∀ w, c ≤ F w := by
    refine ⟨-(2*r*s*b 0),fun w => ?_⟩
    simpa only [plane, inner_zero_right, mul_zero, zero_sub] using majorant h hr hs w 0
  choose p hp using attain hf hb
  refine ⟨envelope F p,(envelope_taylor hf hp).test,?_,?_⟩
  · intro x
    have hi : F (r • x) ≤ 2*r*s*a x := ciSup_le (scaled h hr hs x)
    have how := hp x (r • x)
    unfold envelope
    unfold energy at how ⊢
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at how ⊢
    linarith only [how,hi]
  · intro y
    have hi : 2*s*⟪p y,y⟫ - 2*r*s*b y ≤ F (p y) := majorant h hr hs (p y) y
    have he := square_nonneg ((1-s) • y - p y)
    unfold envelope energy
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y (p y)] at hi he ⊢
    linarith only [hi,he]

end EuclideanRange.Potential

/-!
# A pointwise upper estimate at a scaled midpoint
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {f : E → ℝ} {g : E → E}

lemma Taylor.midpoint (hf : Taylor f g) (x y : E) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    4*r*(f x-f y-⟪g 0,x-y⟫) ≤ r^2*⟪x+y,x+y⟫ + ⟪x-y,x-y⟫ := by
  let z := ((1-r)/2) • (x+y)
  have hu := (abs_le.mp (hf x z)).2
  have hl := (abs_le.mp (hf y z)).1
  have h0 := (real_inner_le_norm (g z-g 0) (x-y)).trans
    (mul_le_mul_of_nonneg_right (hf.contraction z 0) (norm_nonneg _))
  rw [sub_zero, show ‖z‖ = (1-r)/2 * ‖x+y‖ by
    unfold z
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by linarith)]] at h0
  have hb : 2*r*⟪g z-g 0,x-y⟫ ≤ (1-r)/2 * (r^2*⟪x+y,x+y⟫+⟪x-y,x-y⟫) := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left h0 hr.le,
      mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (r*‖x+y‖-‖x-y‖))]
  have ht : f x - f y - ⟪g 0,x-y⟫ ≤
      ⟪g z-g 0,x-y⟫ + (⟪x-z,x-z⟫+⟪y-z,y-z⟫)/2 := by
    simp only [inner_sub_left,inner_sub_right] at hu hl ⊢
    linarith
  have he : ⟪x-z,x-z⟫ + ⟪y-z,y-z⟫ =
      (r^2 * ⟪x+y,x+y⟫ + ⟪x-y,x-y⟫)/2 := by
    unfold z
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [he] at ht
  linarith only [hb,mul_le_mul_of_nonneg_left ht hr.le]

namespace Interior
variable {V U h : ℝ} (d : Interior V U h)
include d

lemma upper_sq : (2 * upper V U h)^2 = (V+U)^2-4*h^2 := by
  have h₀ := mul_nonneg (sub_nonneg.mpr d.cost_pos.le) (show 0 ≤ V+U+2*h by
    have := d.hh
    have := d.hu
    have := d.hv
    positivity)
  unfold upper
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), sq_sqrt (by linarith)]

lemma upper_pos : 0 < upper V U h := by
  have hs := d.cost_pos
  have ht : 0 < V+U+2*h := by linarith only [d.hh,hs]
  unfold upper
  exact div_pos (sqrt_pos.mpr (by linarith only [mul_pos (sub_pos.mpr hs) ht])) (by norm_num)

lemma tangent (hf : Taylor f g) (x y : E) :
    4*h*⟪x,y⟫ ≤ (V+U)*(⟪x,x⟫+⟪y,y⟫) -
      4*upper V U h * (f x - f y - ⟪g 0,x-y⟫) := by
  let r := 2 * upper V U h / (V+U+2*h)
  have hb := d.upper_pos
  have hh := d.hh
  have hs : 0 < V+U+2*h := by linarith only [d.cost_pos,hh]
  have hr : 0 < r := div_pos (by positivity) hs
  have he : r * (V+U+2*h) = 2 * upper V U h := div_mul_cancel₀ _ hs.ne'
  have hq : r^2 * (V+U+2*h) = V+U-2*h := by
    apply mul_right_cancel₀ hs.ne'
    rw [mul_assoc,← sq,← mul_pow, he,d.upper_sq]
    ring
  have hr' : r ≤ 1 := by
    apply (sq_le_sq₀ hr.le zero_le_one).mp
    apply le_of_mul_le_mul_right _ hs
    linarith
  have ht := hf.midpoint x y hr hr'
  have ha := mul_le_mul_of_nonneg_right ht hs.le
  have ha' : 4 * (2*upper V U h) * (f x-f y-⟪g 0,x-y⟫) ≤
      (V+U-2*h)*⟪x+y,x+y⟫ + (V+U+2*h)*⟪x-y,x-y⟫ := by
    rw [← he,← hq]
    linarith only [ha]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_comm x y] at ha' ⊢
  linarith only [ha']

end Interior
end EuclideanRange

/-!
# Centered probability measures and the Kantorovich dual formulation
-/

namespace EuclideanRange.Laws

open MeasureTheory Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace E]
variable {μ ν : Measure E} {V U h : ℝ}

def quad (x : E) := ⟪x,x⟫

/-- The cross moment is defined by the Kantorovich dual problem. -/
def dualValues (μ ν : Measure E) : Set ℝ :=
  {c | ∃ a b : E → ℝ, Integrable a μ ∧ Integrable b ν ∧ Feasible a b ∧
    (∫ x, a x ∂μ) + (∫ y, b y ∂ν) = c}

def cross (μ ν : Measure E) := sInf (dualValues μ ν)

def transportSq (μ ν : Measure E) :=
  (∫ x, quad x ∂μ) + (∫ y, quad y ∂ν) - 2*cross μ ν

def testValues [CompleteSpace E] (μ ν : Measure E) : Set ℝ :=
  {z | ∃ f : E → ℝ, Test f ∧ |(∫ x, f x ∂μ) - (∫ y, f y ∂ν)| = z}

def zeta [CompleteSpace E] (μ ν : Measure E) := sSup (testValues μ ν)

/-- The second moment is the trace of the covariance matrix. -/
structure Centered (μ : Measure E) (V : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  second : Integrable quad μ
  moment : (∫ x, quad x ∂μ) = V
  linear : ∀ z : E, Integrable (fun x => ⟪z,x⟫) μ
  mean : ∀ z : E, (∫ x, ⟪z,x⟫ ∂μ) = 0

omit [MeasurableSpace E] in
lemma zeroTest [CompleteSpace E] : Test (fun _ : E => (0:ℝ)) := by
  apply Taylor.test (g := fun _ => 0)
  intro x y
  simpa using div_nonneg (square_nonneg (x-y)) (by norm_num : 0 ≤ (2:ℝ))

omit [MeasurableSpace E] in
lemma negTest [CompleteSpace E] {f : E → ℝ} (hf : Test f) :
    Test (fun x => -f x) := by
  obtain ⟨g,hg⟩ := test_iff_taylor.mp hf
  apply Taylor.test (g := fun x => -g x)
  intro x y
  rw [inner_neg_left,show -f x - -f y - -⟪g y,x-y⟫ =
    -(f x-f y-⟪g y,x-y⟫) by ring,abs_neg]
  exact hg x y

lemma test_nonempty [CompleteSpace E] (μ ν : Measure E) :
    (testValues μ ν).Nonempty := ⟨_,_,zeroTest,rfl⟩

namespace Centered

variable (x : Centered μ V) (y : Centered ν U)
include x y

lemma dual_nonempty : (dualValues μ ν).Nonempty := by
  refine ⟨_,fun u => (1/2)*quad u,fun v => (1/2)*quad v,
    x.second.const_mul _,y.second.const_mul _,?_,rfl⟩
  intro u v
  have h := square_nonneg (u-v)
  unfold quad
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm u v] at h
  linarith

lemma dual_zero : 0 ∈ lowerBounds (dualValues μ ν) := by
  letI := x.prob
  letI := y.prob
  rintro _ ⟨a,b,ha,hb,h,rfl⟩
  have hi (u : E) : -(∫ v, b v ∂ν) ≤ a u := by
    have hi := integral_mono (y.linear u)
      ((integrable_const (μ := ν) (a u)).add hb) (fun v => h u v)
    simp only [Pi.add_apply] at hi
    rw [y.mean,integral_add (integrable_const _) hb,integral_const,
      measureReal_univ_eq_one,one_smul] at hi
    linarith
  have hq := integral_mono (integrable_const (μ := μ) (-(∫ v, b v ∂ν))) ha hi
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hq
  linarith

lemma dual_bounded : BddBelow (dualValues μ ν) := ⟨0,x.dual_zero y⟩

lemma cross_nonneg : 0 ≤ cross μ ν := le_csInf (x.dual_nonempty y) (x.dual_zero y)

lemma cost : transportSq μ ν = V+U-2*cross μ ν := by
  rw [transportSq,x.moment,y.moment]

omit y in
lemma integrable [BorelSpace E] [CompleteSpace E] {f : E → ℝ} (hf : Test f) :
    Integrable f μ := by
  letI := x.prob
  obtain ⟨g,hg,hl⟩ := hf
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hg t).differentiableAt.continuousAt)
  have ht : Taylor f g := by
    intro u v
    have h := (test_iff_taylor.mp (show Test f from ⟨g,hg,hl⟩))
    obtain ⟨g',h'⟩ := h
    rw [(hg v).unique (h'.gradient v)]
    exact h' u v
  apply ((x.second.const_mul (1/2)).add
    ((integrable_const (μ := μ) |f 0|).add (x.linear (g 0)).norm)).mono' hc.aestronglyMeasurable
  filter_upwards with u
  have hb := ht u 0
  rw [sub_zero] at hb
  simp only [Pi.add_apply, Real.norm_eq_abs,quad]
  have h₁ := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (f 0),neg_le_abs (f 0),
    le_abs_self ⟪g 0,u⟫, neg_le_abs ⟪g 0,u⟫]

end Centered
end EuclideanRange.Laws

/-!
# Sharp bounds for the second Zolotarev distance
-/

namespace EuclideanRange.Laws

open MeasureTheory Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace E]
variable {μ ν : Measure E} {V U h : ℝ}

namespace Centered

variable [BorelSpace E] [CompleteSpace E]
variable (x : Centered μ V) (y : Centered ν U)
include x y

theorem test_upper (d : Interior V U h) (he : h ≤ cross μ ν) {f : E → ℝ} (hf : Test f) :
    (∫ u, f u ∂μ) - (∫ v, f v ∂ν) ≤ upper V U h := by
  obtain ⟨g,hg⟩ := test_iff_taylor.mp hf
  let B := upper V U h
  let p (u : E) := f u - ⟪g 0,u⟫
  let a (u : E) := ((V+U)*quad u - (4*B)*p u)/(4*h)
  let b (v : E) := ((V+U)*quad v + (4*B)*p v)/(4*h)
  have hh : 0 < h := d.hh
  have hb : 0 < B := d.upper_pos
  have ha : Integrable p μ := (x.integrable hf).sub (x.linear _)
  have hc : Integrable p ν := (y.integrable hf).sub (y.linear _)
  have hp : Integrable a μ := ((x.second.const_mul _).sub (ha.const_mul _)).div_const _
  have hq : Integrable b ν := ((y.second.const_mul _).add (hc.const_mul _)).div_const _
  have hf' : Feasible a b := by
    intro u v
    unfold a b p quad
    rw [← add_div, le_div_iff₀ (by positivity : 0 < 4*h)]
    have hi := d.tangent hg u v
    rw [inner_sub_right] at hi
    change 4*h*⟪u,v⟫ ≤ (V+U)*(⟪u,u⟫+⟪v,v⟫) -
      4*B*(f u-f v-(⟪g 0,u⟫-⟪g 0,v⟫)) at hi
    linarith only [hi]
  have h0 : h ≤ (∫ u, a u ∂μ) + (∫ v, b v ∂ν) :=
    he.trans (csInf_le (x.dual_bounded y) ⟨a,b,hp,hq,hf',rfl⟩)
  unfold a b at h0
  rw [integral_div,integral_div,integral_sub (x.second.const_mul _) (ha.const_mul _),
      integral_add (y.second.const_mul _) (hc.const_mul _)] at h0
  simp only [integral_const_mul,x.moment,y.moment] at h0
  unfold p at h0
  rw [integral_sub (x.integrable hf) (x.linear _),integral_sub (y.integrable hf) (y.linear _),
    x.mean,y.mean,← add_div,le_div_iff₀ (by positivity : 0 < 4*h)] at h0
  have he : (2*B)^2 = (V+U)^2-4*h^2 := d.upper_sq
  change _ ≤ B
  apply le_of_mul_le_mul_left _ hb
  linarith only [he,h0]

theorem upper_at (d : Interior V U h) (he : h ≤ cross μ ν) :
    zeta μ ν ≤ upper V U h := by
  apply csSup_le (test_nonempty μ ν)
  rintro _ ⟨f,hf,rfl⟩
  have hn := x.test_upper y d he (negTest hf)
  rw [integral_neg,integral_neg] at hn
  exact abs_le.mpr ⟨by linarith only [hn],x.test_upper y d he hf⟩

omit y [BorelSpace E] [CompleteSpace E] in
lemma moment_nonneg : 0 ≤ V := by
  rw [← x.moment]
  exact integral_nonneg (fun _ => square_nonneg _)

omit [BorelSpace E] [CompleteSpace E] in
lemma cross_sq : cross μ ν ^ 2 ≤ V*U := by
  have aux (t : ℝ) (ht : 0 < t) : 2*t*cross μ ν ≤ V+t^2*U := by
    have hi : (∫ u, quad u/(2*t) ∂μ) + (∫ v, t^2*quad v/(2*t) ∂ν) ∈ dualValues μ ν := by
      refine ⟨_,_,x.second.div_const (2*t),(y.second.const_mul (t^2)).div_const (2*t),?_,rfl⟩
      intro u v
      rw [← add_div,le_div_iff₀ (by positivity : 0 < 2*t)]
      have hn := square_nonneg (u-t • v)
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm u v] at hn
      unfold quad
      linarith only [hn]
    have he := csInf_le (x.dual_bounded y) hi
    rw [integral_div,integral_div,integral_const_mul,x.moment,y.moment,
      ← add_div,le_div_iff₀ (by positivity : 0 < 2*t),mul_comm] at he
    exact he
  have hv := x.moment_nonneg
  have hu := y.moment_nonneg
  rcases (x.cross_nonneg y).eq_or_lt with he|hh
  · rw [← he, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hv hu
  rcases hu.eq_or_lt with he|hu
  · have hg := aux ((V+1)/cross μ ν) (by positivity)
    rw [← he,mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hh.ne'] at hg
    linarith
  · have hg := aux (cross μ ν/U) (by positivity)
    field_simp at hg
    linarith

omit y in
lemma crude {f : E → ℝ} (hf : Test f) :
    |(∫ u, f u ∂μ) - f 0| ≤ V / 2 := by
  letI := x.prob
  obtain ⟨g,hg⟩ := test_iff_taylor.mp hf
  have hi := ((x.integrable hf).sub (integrable_const (μ := μ) (f 0))).sub (x.linear (g 0))
  have he (u : E) : |f u - f 0 - ⟪g 0,u⟫| ≤ quad u/2 := by
    simpa [quad] using hg u 0
  have hp := (abs_integral_le_integral_abs (μ := μ) (f := fun u => f u - f 0 - ⟪g 0,u⟫)).trans
    (integral_mono hi.abs (x.second.div_const 2) he)
  have ht : Integrable (fun u => f u - f 0) μ := (x.integrable hf).sub (integrable_const _)
  rw [integral_sub ht (x.linear (g 0)),
    integral_sub (x.integrable hf) (integrable_const _),integral_const,measureReal_univ_eq_one,
    one_smul,x.mean,sub_zero,integral_div,x.moment] at hp
  exact hp

lemma crude_bound : (V+U)/2 ∈ upperBounds (testValues μ ν) := by
  rintro _ ⟨f,hf,rfl⟩
  have h₁ := abs_le.mp (x.crude hf)
  have h₂ := abs_le.mp (y.crude hf)
  apply abs_le.mpr
  constructor <;> linarith

theorem universal_upper : zeta μ ν ≤ upper V U (cross μ ν) := by
  have hv := x.moment_nonneg
  have hu := y.moment_nonneg
  rcases (x.cross_nonneg y).eq_or_lt with he|hh
  · rw [← he,upper,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,sqrt_sq (add_nonneg hv hu)]
    exact csSup_le (test_nonempty μ ν) (x.crude_bound y)
  have hb := x.cross_sq y
  have hm := lt_of_lt_of_le (sq_pos_of_pos hh) hb
  have hcl : IsClosed {t | zeta μ ν ≤ upper V U t} :=
    isClosed_le continuous_const (by unfold upper; fun_prop)
  have hsub : Ioo (0:ℝ) (cross μ ν) ⊆ {t | zeta μ ν ≤ upper V U t} := by
    rintro t ⟨ht,ht'⟩
    apply x.upper_at y _ ht'.le
    exact ⟨pos_of_mul_pos_left hm hu,pos_of_mul_pos_right hm hv,ht,
      lt_of_lt_of_le ((sq_lt_sq₀ ht.le hh.le).mpr ht') hb⟩
  have hc := closure_minimal hsub hcl
  rw [closure_Ioo hh.ne] at hc
  exact hc ⟨hh.le, le_rfl⟩

theorem test_le {f : E → ℝ} (hf : Test f) :
    (∫ u, f u ∂μ) - (∫ v, f v ∂ν) ≤ zeta μ ν :=
  (le_abs_self _).trans (le_csSup ⟨_,x.crude_bound y⟩ ⟨f,hf,rfl⟩)

theorem weighted [FiniteDimensional ℝ E] {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (2*r-r^2)*V+(2*s-s^2)*U-2*r*s*cross μ ν-(V+U)/2 ≤ zeta μ ν := by
  have ht : 0 < 2*r*s := by positivity
  have he : ((2*r-r^2)*V+(2*s-s^2)*U-(V+U)/2-zeta μ ν)/(2*r*s) ≤ cross μ ν := by
    apply le_csInf (x.dual_nonempty y)
    rintro _ ⟨a,b,ha,hb,h,rfl⟩
    obtain ⟨f,hf,h₁,h₂⟩ := separation h hr hs
    have hi := x.test_le y hf
    have h₃ := integral_mono (((x.second.const_mul (2*r-r^2-1/2)).sub (ha.const_mul (2*r*s))))
      (x.integrable hf) (fun u => h₁ u)
    have h₄ := integral_mono (y.integrable hf)
      ((y.second.const_mul (1/2-2*s+s^2)).add (hb.const_mul (2*r*s))) (fun v => h₂ v)
    simp only [Pi.add_apply, Pi.sub_apply] at h₃ h₄
    rw [integral_sub (x.second.const_mul _) (ha.const_mul _)] at h₃
    rw [integral_add (y.second.const_mul _) (hb.const_mul _)] at h₄
    simp only [integral_const_mul, x.moment,y.moment] at h₃ h₄
    apply (div_le_iff₀ ht).mpr
    linarith only [hi,h₃,h₄]
  linarith only [(div_le_iff₀ ht).mp he]

lemma quadratic : |V-U|/2 ≤ zeta μ ν := by
  let f := fun u : E => (1/2)*quad u
  have hf : Test f := by
    apply Taylor.test (g := id)
    intro u v
    change |(1/2)*⟪u,u⟫ - (1/2)*⟪v,v⟫ - ⟪v,u-v⟫| ≤ ⟪u-v,u-v⟫/2
    have hn := square_nonneg (u-v)
    rw [abs_le]
    simp only [inner_sub_left,inner_sub_right,real_inner_comm u v] at hn ⊢
    constructor <;> linarith
  have h₁ := x.test_le y hf
  have h₂ := x.test_le y (negTest hf)
  rw [integral_neg,integral_neg] at h₂
  unfold f at h₁ h₂
  simp only [integral_const_mul,x.moment,y.moment] at h₁ h₂
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), abs_le]
  constructor <;> linarith

theorem universal_lower [FiniteDimensional ℝ E] :
    lower V U (cross μ ν) ≤ zeta μ ν := by
  unfold lower
  split
  next h =>
    have hn := x.cross_nonneg y
    obtain ⟨hv,hu⟩ := lt_min_iff.mp h
    have hd : 0 < V*U-cross μ ν^2 := by
      rw [sub_pos, sq]
      exact (mul_le_mul_of_nonneg_right hv.le hn).trans_lt
        (mul_lt_mul_of_pos_left hu (lt_of_le_of_lt hn hv))
    have h₁ := mul_pos (lt_of_le_of_lt hn hu) (sub_pos.mpr (lt_min_iff.mp h).1)
    have h₂ := mul_pos (lt_of_le_of_lt hn hv) (sub_pos.mpr (lt_min_iff.mp h).2)
    apply le_trans _ (x.weighted y (div_pos h₁ hd) (div_pos h₂ hd))
    apply le_of_eq
    field_simp
    ring
  next => exact x.quadratic y

end Centered
end EuclideanRange.Laws

/-!
# Two-point laws as Borel probability measures
-/

namespace EuclideanRange

open MeasureTheory Laws Potential

section Atomic

variable {E : Type*} [MeasurableSpace E]

/-- The mass at the first atom has odds a. -/
def atoms (a : ℝ) (x y : E) : Measure E :=
  ENNReal.ofReal (a/(1+a)) • Measure.dirac x +
  ENNReal.ofReal (1/(1+a)) • Measure.dirac y

lemma atoms_probability {a : ℝ} (ha : 0 < a) (x y : E) :
    IsProbabilityMeasure (atoms a x y) := by
  rw [isProbabilityMeasure_iff,atoms,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← add_div,add_comm a,div_self (by positivity),ENNReal.ofReal_one]

variable [MeasurableSingletonClass E]

lemma integrable_atoms (a : ℝ) (x y : E) (f : E → ℝ) : Integrable f (atoms a x y) :=
  ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

lemma integral_atoms {a : ℝ} (ha : 0 < a) (x y : E) (f : E → ℝ) :
    (∫ z, f z ∂(atoms a x y)) = (a*f x + f y)/(1+a) := by
  unfold atoms
  rw [integral_add_measure
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,smul_eq_mul]
  ring

end Atomic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

def firstLaw (a : ℝ) (u : E) := atoms a (-u) (a • u)

namespace Pair
variable (P : Pair E)

def left : Measure E := firstLaw P.a P.u
def right : Measure E := atoms P.b P.v (-(P.b • P.v))

lemma left_integral (f : E → ℝ) : (∫ x, f x ∂P.left) = P.X f :=
  integral_atoms P.ha _ _ _

lemma right_integral (f : E → ℝ) : (∫ x, f x ∂P.right) = P.Y f := by
  rw [right,integral_atoms P.hb,Y,add_comm (P.b * f P.v)]

lemma left_centered : Centered P.left P.V := by
  refine ⟨atoms_probability P.ha _ _,integrable_atoms _ _ _ _,?_,
    fun _ => integrable_atoms _ _ _ _,?_⟩
  · rw [P.left_integral]
    exact P.moments.1
  · intro z
    rw [P.left_integral]
    exact (P.centered z).1

lemma right_centered : Centered P.right P.U := by
  refine ⟨atoms_probability P.hb _ _,integrable_atoms _ _ _ _,?_,
    fun _ => integrable_atoms _ _ _ _,?_⟩
  · rw [P.right_integral]
    exact P.moments.2
  · intro z
    rw [P.right_integral]
    exact (P.centered z).2

theorem zeta_eq [CompleteSpace E] : Laws.zeta P.left P.right = P.zeta := by
  unfold Laws.zeta zeta testValues values
  simp only [P.left_integral,P.right_integral]

omit [MeasurableSpace E] [BorelSpace E] in
lemma dual_lower {p q : E → ℝ} (hp : Feasible p q) : P.H ≤ P.X p + P.Y q := by
  have h₁ := hp (-P.u) (-(P.b • P.v))
  have h₂ := hp (-P.u) P.v
  have h₃ := hp (P.a • P.u) P.v
  simp only [inner_neg_left,inner_neg_right,real_inner_smul_right,real_inner_smul_left,
    neg_neg] at h₁ h₂ h₃
  have ha := P.ha
  have hb := P.hb
  unfold H X Y
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+P.a by positivity),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr P.hab),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+P.b by positivity)]

end Pair
end EuclideanRange

/-!
# The atomic transport cost agrees with the Kantorovich dual value
-/

namespace EuclideanRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory Laws Potential

namespace Pair

variable (P : Pair E)

lemma dual_witness : ∃ p q : E → ℝ, Feasible p q ∧ P.X p + P.Y q ≤ P.H := by
  classical
  let M := (1+P.b^2)*⟪P.v,P.v⟫
  let p (x : E) := if x = -P.u ∨ x = P.a • P.u then ⟪x,P.v⟫ else ⟪x,x⟫/2+M
  let q (y : E) := max ⟪-P.u,y-P.v⟫ (max ⟪P.a • P.u,y-P.v⟫ (⟪y,y⟫/2-M))
  have ha := P.ha
  have hb := P.hb
  have hv := square_nonneg P.v
  have hh : 0 ≤ ⟪P.u,P.v⟫ := P.huv
  refine ⟨p,q,?_,?_⟩
  · intro x y
    unfold p q
    split
    next he =>
      rw [add_comm ⟪x,P.v⟫,← sub_le_iff_le_add,← inner_sub_right]
      rcases he with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_left _ _)
    next =>
      apply le_trans _ (add_le_add_left (le_max_of_le_right
        (le_max_right _ (⟪y,y⟫/2-M))) _)
      have hn := square_nonneg (x-y)
      rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x y] at hn
      linarith only [hn]
  · have hp : P.X p = 0 := by
      unfold X p
      simp only [true_or, or_true, if_true,inner_neg_left,real_inner_smul_left]
      ring
    have hq : q P.v ≤ 0 := by
      unfold q M
      rw [sub_self,inner_zero_right,inner_zero_right]
      exact max_le le_rfl (max_le le_rfl (by nlinarith [mul_nonneg (sq_nonneg P.b) hv]))
    have ht : q (-(P.b • P.v)) ≤ (1+P.b)*⟪P.u,P.v⟫ := by
      unfold q M
      simp only [inner_neg_left,inner_neg_right,inner_sub_right,real_inner_smul_left,
        real_inner_smul_right]
      apply max_le (by linarith)
      apply max_le
      · nlinarith [mul_nonneg ha.le hh, mul_nonneg hb.le hh,
          mul_nonneg (mul_pos ha hb).le hh]
      · nlinarith [mul_nonneg (sq_nonneg P.b) hv,mul_nonneg hb.le hh]
    rw [hp,zero_add,Y,H,div_le_iff₀ (by positivity : 0 < 1+P.b)]
    linarith only [ht,mul_nonpos_of_nonneg_of_nonpos hb.le hq]

variable [MeasurableSpace E] [BorelSpace E]

theorem dual_cross : cross P.left P.right = P.H := by
  have hm : IsLeast (dualValues P.left P.right) P.H := by
    obtain ⟨p,q,h,h'⟩ := P.dual_witness
    constructor
    · refine ⟨p,q,integrable_atoms _ _ _ _,integrable_atoms _ _ _ _,h,?_⟩
      rw [P.left_integral,P.right_integral]
      exact le_antisymm h' (P.dual_lower h)
    · rintro _ ⟨f,g,_,_,hf,rfl⟩
      rw [P.left_integral,P.right_integral]
      exact P.dual_lower hf
  exact hm.csInf_eq

theorem primal_dual : transportSq P.left P.right = P.wSq := by
  rw [P.left_centered.cost P.right_centered,P.dual_cross,P.wSq_eq]

end Pair
end EuclideanRange

/-!
# Attainable distances among all centered probability measures
-/

namespace EuclideanRange.Laws

open MeasureTheory Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace E]
variable {μ ν : Measure E} {V U h : ℝ}

variable [BorelSpace E] [CompleteSpace E] [FiniteDimensional ℝ E]

def admissible (μ ν : Measure E) (V U h : ℝ) : Prop :=
  Centered μ V ∧ Centered ν U ∧ transportSq μ ν = V+U-2*h

def partners (μ : Measure E) (V U h : ℝ) : Set ℝ :=
  {z | ∃ ν, admissible μ ν V U h ∧ zeta μ ν = z}

def possible (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [CompleteSpace E] (V U h : ℝ) : Set ℝ :=
  {z | ∃ μ : Measure E, z ∈ partners μ V U h}

theorem law_bounds (hg : admissible μ ν V U h) :
    zeta μ ν ∈ Icc (lower V U h) (upper V U h) := by
  obtain ⟨x,y,ht⟩ := hg
  rw [x.cost y] at ht
  have he : cross μ ν = h := by linarith only [ht]
  rw [← he]
  exact ⟨x.universal_lower y,x.universal_upper y⟩

theorem realize_atoms (hd : 2 ≤ Module.finrank ℝ E) {a z : ℝ} {u : E}
    (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V)
    (hz : z ∈ Icc (lower V U h) (upper V U h)) :
    ∃ P : Pair E, P.a = a ∧ P.u = u ∧ P.left = firstLaw a u ∧
      admissible P.left P.right V U h ∧ zeta P.left P.right = z := by
  rw [← d.scalar_interval] at hz
  obtain ⟨k,hk,rfl⟩ := hz
  have hu : u ≠ 0 := by
    intro he
    have hh := d.hv
    rw [← hv,he,inner_zero_left,mul_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨w,hw,ho⟩ := orthogonal_unit hd hu
  obtain ⟨P,ha',hu',hV,hU,hH,hK⟩ := direction d ha hv hw ho hk
  refine ⟨P,ha',hu',?_,⟨?_,?_,?_⟩,?_⟩
  · rw [Pair.left,ha',hu']
  · rw [← hV]
    exact P.left_centered
  · rw [← hU]
    exact P.right_centered
  · rw [P.primal_dual,P.wSq_eq,hV,hU,hH]
  · rw [P.zeta_eq,P.binary_formula (hH.symm ▸ d.hh)
      (by rw [hH,hV,hU];exact d.cost_pos),hV,hU,hH,hK]

theorem prescribed_first (hd : 2 ≤ Module.finrank ℝ E) {a : ℝ} {u : E}
    (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V) :
    partners (firstLaw a u) V U h = Icc (lower V U h) (upper V U h) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ν,hg,rfl⟩
    exact law_bounds hg
  · intro z hz
    obtain ⟨P,_,_,hp,hg,he⟩ := realize_atoms hd d ha hv hz
    rw [← hp]
    exact ⟨P.right,hg,he⟩

theorem full_range (hd : 2 ≤ Module.finrank ℝ E) (d : Interior V U h) :
    possible E V U h = Icc (lower V U h) (upper V U h) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨μ,ν,hg,rfl⟩
    exact law_bounds hg
  · have hp : 0 < Module.finrank ℝ E := by omega
    obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
    have hq := real_inner_self_pos.mpr hu
    have ha := div_pos d.hv hq
    intro z hz
    refine ⟨firstLaw (V/⟪u,u⟫) u,?_⟩
    rw [prescribed_first hd d ha (div_mul_cancel₀ _ hq.ne')]
    exact hz

end EuclideanRange.Laws

open scoped ENNReal Topology
open CompactlySupported CompactlySupportedContinuousMap Filter MeasureTheory

namespace EuclideanRange.Laws

/-!
# From the quadratic dual to an optimal coupling

Extend the projection onto the real coordinate to a positive linear
functional for the cone below. Its restriction to continuous functions
with compact support determines a measure on the product space.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

namespace Centered
variable (x : Centered μ V) (y : Centered ν U)
include x y

lemma scaled_dual {a b : E → ℝ} (ha : Integrable a μ) (hb : Integrable b ν)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ u v, t*⟪u,v⟫ ≤ a u + b v) :
    t*cross μ ν ≤ (∫ u, a u ∂μ) + ∫ v, b v ∂ν := by
  rcases ht.eq_or_lt with h0|ht
  · letI := x.prob
    letI := y.prob
    have hi (u : E) : -(∫ v, b v ∂ν) ≤ a u := by
      have hh := integral_mono (integrable_const (μ := ν) (0:ℝ))
        ((integrable_const (μ := ν) (a u)).add hb)
        (fun v => by simpa [← h0] using h u v)
      simp only [Pi.add_apply] at hh
      rw [integral_add (integrable_const _) hb,integral_const,integral_const,
        measureReal_univ_eq_one,one_smul,one_smul] at hh
      linarith
    have hq := integral_mono (integrable_const (μ := μ) (-(∫ v, b v ∂ν))) ha hi
    rw [integral_const,measureReal_univ_eq_one,one_smul] at hq
    rw [← h0, zero_mul]
    linarith
  · have hd : (∫ u, a u/t ∂μ) + (∫ v, b v/t ∂ν) ∈ dualValues μ ν := by
      refine ⟨fun u => a u/t, fun v => b v/t, ha.div_const _, hb.div_const _, ?_, rfl⟩
      intro u v
      rw [← add_div,le_div_iff₀ ht,mul_comm]
      exact h u v
    have hc := csInf_le (x.dual_bounded y) hd
    rw [integral_div,integral_div,← add_div,le_div_iff₀ ht,mul_comm] at hc
    exact hc

end Centered

namespace Duality

variable (μ ν)

def cone : ConvexCone ℝ (C_c(E × E, ℝ) × ℝ) where
  carrier := {p | ∃ (a b : E → ℝ) (t : ℝ),
    Integrable a μ ∧ Integrable b ν ∧ 0 ≤ t ∧
    (∀ u v, t*⟪u,v⟫ ≤ a u + b v + p.1 (u,v)) ∧
    (∫ u, a u ∂μ) + (∫ v, b v ∂ν) ≤ p.2 + t*cross μ ν}
  add_mem' := by
    rintro p ⟨a,b,t,ha,hb,ht,h,hc⟩ q ⟨c,d,s,hc',hd,hs,h',hc''⟩
    refine ⟨fun u => a u+c u,fun v => b v+d v,t+s,ha.add hc',hb.add hd,
      add_nonneg ht hs,?_,?_⟩
    · intro u v
      change _ ≤ _ + (p.1 (u,v) + q.1 (u,v))
      linarith only [h u v,h' u v]
    · rw [integral_add ha hc',integral_add hb hd,Prod.snd_add]
      linarith only [hc,hc'']
  smul_mem' := by
    rintro k hk p ⟨a,b,t,ha,hb,ht,h,hc⟩
    refine ⟨fun u => k*a u,fun v => k*b v,k*t,ha.const_mul _,hb.const_mul _,
      mul_nonneg hk.le ht,?_,?_⟩
    · intro u v
      change _ ≤ _ + k*p.1 (u,v)
      linarith only [mul_le_mul_of_nonneg_left (h u v) hk.le]
    · rw [integral_const_mul,integral_const_mul]
      change _ ≤ k*p.2 + _
      linarith only [mul_le_mul_of_nonneg_left hc hk.le]

def Dominated (L : C_c(E × E, ℝ) →ₚ[ℝ] ℝ) : Prop :=
  ∀ (f : C_c(E × E, ℝ)) (a b : E → ℝ) (t : ℝ),
    Integrable a μ → Integrable b ν → 0 ≤ t →
    (∀ u v, f (u,v) ≤ a u + b v - t*⟪u,v⟫) →
    L f ≤ (∫ u, a u ∂μ) + (∫ v, b v ∂ν) - t*cross μ ν

variable {μ ν}

theorem extend (x : Centered μ V) (y : Centered ν U) :
    ∃ L, Dominated μ ν L := by
  letI := x.prob
  letI := y.prob
  let F := C_c(E × E, ℝ)
  let p := (LinearMap.snd ℝ F ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ F ℝ))
  have hp : ∀ z : p.domain, (z.val ∈ cone μ ν) → 0 ≤ p z := by
    rintro ⟨⟨f,r⟩,hf⟩ ⟨a,b,t,ha,hb,ht,h,hc⟩
    change f = (0 : C_c(E × E, ℝ)) at hf
    change 0 ≤ r
    change _ ≤ r + _ at hc
    have hv := x.scaled_dual y ha hb ht (fun u v => by
      have hv := h u v
      change _ ≤ _ + f (u,v) at hv
      rw [hf] at hv
      change _ ≤ _ + (0:ℝ) at hv
      simpa using hv)
    linarith
  have hd : ∀ z : F × ℝ, ∃ w : p.domain, w.val + z ∈ cone μ ν := by
    rintro ⟨f,r⟩
    obtain ⟨c,hc⟩ := (-f).continuous.bddAbove_range_of_hasCompactSupport (-f).hasCompactSupport
    refine ⟨⟨(0,c-r),by exact LinearMap.mem_ker.mpr rfl⟩,fun _ => c,fun _ => 0,0,
      integrable_const _,integrable_const _,le_rfl,?_,?_⟩
    · intro u v
      have hi : -f (u,v) ≤ c := hc ⟨(u,v),rfl⟩
      change _ ≤ c + 0 + (0 + f (u,v))
      linarith
    · change _ ≤ c-r+r+_
      simp
  obtain ⟨g,hg,hpos⟩ := riesz_extension (cone μ ν) p hp hd
  let l : C_c(E × E, ℝ) →ₗ[ℝ] ℝ := g.comp (LinearMap.inl ℝ F ℝ)
  have hsplit (f : C_c(E × E, ℝ)) (r : ℝ) : g (f,r) = l f + r := by
    have hh : g (0,r) = r := hg ⟨(0,r),LinearMap.mem_ker.mpr rfl⟩
    change g (f,r) = g (f,0) + r
    calc
      g (f,r) = g ((f,0)+(0,r)) := by simp
      _ = g (f,0)+r := by rw [map_add,hh]
  have hmono : ∀ f, 0 ≤ f → 0 ≤ l f := by
    intro f hf
    apply hpos (f,0)
    refine ⟨fun _ => 0,fun _ => 0,0,integrable_const _,integrable_const _,le_rfl,?_,?_⟩
    · intro u v
      simpa using (show 0 ≤ f (u,v) from hf (u,v))
    · simp
  refine ⟨PositiveLinearMap.mk₀ l hmono,?_⟩
  intro f a b t ha hb ht h
  let r := (∫ u, a u ∂μ) + (∫ v, b v ∂ν) - t*cross μ ν
  have hc : (-f,r) ∈ cone μ ν := by
    refine ⟨a,b,t,ha,hb,ht,?_,?_⟩
    · intro u v
      change _ ≤ _ + -f (u,v)
      linarith only [h u v]
    · change _ ≤ r + _
      exact (sub_add_cancel _ _).symm.le
  have hm := hpos _ hc
  rw [hsplit,map_neg] at hm
  change l f ≤ r
  linarith

end Duality
end EuclideanRange.Laws

namespace EuclideanRange.Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

namespace Duality

/-!
# Recovering a finite measure from the extension
-/

variable [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
lemma cutoffs : ∃ φ : ℕ → C_c(E × E, ℝ), (∀ n z, φ n z ∈ Icc 0 1) ∧
    ∀ n : ℕ, ∀ z : E × E, ‖z‖ ≤ (n:ℝ) → φ n z = 1 := by
  have aux (n : ℕ) : ∃ f : C_c(E × E, ℝ), (∀ z, f z ∈ Icc 0 1) ∧
      ∀ z : E × E, ‖z‖ ≤ (n:ℝ) → f z = 1 := by
    obtain ⟨f,hf,_,hc,h⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall (0:E × E) (n:ℝ)) isClosed_empty (disjoint_empty _)
    exact ⟨⟨f,hc⟩,h,fun z hz => hf (by simpa using hz : z ∈ Metric.closedBall 0 (n:ℝ))⟩
  choose φ h h' using aux
  exact ⟨φ,h,h'⟩

variable {L : C_c(E × E, ℝ) →ₚ[ℝ] ℝ}
variable (x : Centered μ V) (y : Centered ν U) (d : Dominated μ ν L)
include x y d

theorem finite : IsFiniteMeasure (RealRMK.rieszMeasure L) := by
  letI := x.prob
  letI := y.prob
  obtain ⟨φ,hφ,hball⟩ := cutoffs (E := E)
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0:E × E) (n:ℝ)) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  constructor
  rw [← Metric.iUnion_closedBall_nat (0 : E × E),hm.measure_iUnion]
  refine lt_of_le_of_lt (b := 1) (iSup_le fun n => ?_) ENNReal.one_lt_top
  have hi := d (φ n) (fun _ => 1) (fun _ => 0) 0 (integrable_const _) (integrable_const _)
    le_rfl (fun u v => by simpa using (hφ n (u,v)).2)
  have hle : L (φ n) ≤ 1 := by simpa using hi
  apply (RealRMK.rieszMeasure_le_of_eq_one L (f := φ n) (fun z => (hφ n z).1)
    (isCompact_closedBall _ _) (fun z hz => hball n z (by simpa using hz))).trans
  exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)

omit x y d [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma tail {z : E × E} {n : ℕ} {δ M : ℝ} (hd : 0 < δ)
    (hn : max 1 (M/δ) ≤ (n:ℝ)) (hz : (n:ℝ) ≤ ‖z‖) :
    M ≤ δ*(quad z.1 + quad z.2) := by
  have hh := hn.trans hz
  have hi : M ≤ δ*‖z‖ := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hh
  have hg : 1 ≤ ‖z‖ := (le_max_left _ _).trans hh
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hq : ‖z‖ ≤ ‖z‖^2 := by nlinarith
  apply hq.trans
  rw [Prod.norm_def,quad,quad,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖z.2‖]

theorem bound {f : E × E → ℝ} {M : ℝ} (hc : Continuous f)
    (hi : Integrable f (RealRMK.rieszMeasure L)) (hM : ∀ z, -M ≤ f z)
    {a b : E → ℝ} {t : ℝ} (ha : Integrable a μ) (hb : Integrable b ν)
    (ht : 0 ≤ t) (h : ∀ u v, f (u,v) ≤ a u + b v - t*⟪u,v⟫) :
    (∫ z, f z ∂RealRMK.rieszMeasure L) ≤
      (∫ u, a u ∂μ) + (∫ v, b v ∂ν) - t*cross μ ν := by
  obtain ⟨φ,hφ,hball⟩ := cutoffs (E := E)
  let F (n : ℕ) : C_c(E × E, ℝ) :=
    ⟨⟨fun z => f z * φ n z,hc.mul (φ n).continuous⟩,(φ n).hasCompactSupport.mul_left⟩
  have lim : Tendsto (fun n => ∫ z, F n z ∂RealRMK.rieszMeasure L) atTop
      (𝓝 (∫ z, f z ∂RealRMK.rieszMeasure L)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (F n).continuous.aestronglyMeasurable) hi.norm
    · intro n
      filter_upwards with z
      change ‖f z * φ n z‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (φ n z),abs_of_nonneg (hφ n z).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hφ n z).2
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n hn
      change f z = f z * φ n z
      rw [hball n z hn,mul_one]
  by_contra! hlt
  obtain ⟨δ,hδ,hδ'⟩ := exists_pos_mul_lt (sub_pos.mpr hlt) (V+U)
  have aux : (∫ z, f z ∂RealRMK.rieszMeasure L) ≤
      (∫ u, a u ∂μ) + (∫ v, b v ∂ν) - t*cross μ ν + (V+U)*δ := by
    apply le_of_tendsto lim
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 (M/δ)))] with n hn
    rw [RealRMK.integral_rieszMeasure]
    have he (u v : E) : F n (u,v) ≤ (a u + δ*quad u) + (b v + δ*quad v) - t*⟪u,v⟫ := by
      have hu : 0 ≤ δ*quad u := mul_nonneg hδ.le (square_nonneg _)
      have hv : 0 ≤ δ*quad v := mul_nonneg hδ.le (square_nonneg _)
      change f (u,v) * φ n (u,v) ≤ _
      rcases le_total ‖(u,v)‖ (n:ℝ) with hle|hge
      · rw [hball n (u,v) hle,mul_one]
        linarith only [h u v,hu,hv]
      have htail : M ≤ δ*(quad u + quad v) := tail hδ hn hge
      rcases le_total 0 (f (u,v)) with hp|hm
      · linarith only [h u v,hu,hv,mul_le_of_le_one_right hp (hφ n (u,v)).2]
      · linarith only [h u v,hM (u,v),htail,mul_nonpos_of_nonpos_of_nonneg hm (hφ n (u,v)).1]
    have hr := d (F n) (fun u => a u + δ*quad u) (fun v => b v + δ*quad v) t
      (ha.add (x.second.const_mul δ)) (hb.add (y.second.const_mul δ)) ht he
    rw [integral_add ha (x.second.const_mul δ),integral_add hb (y.second.const_mul δ),
      integral_const_mul,integral_const_mul,x.moment,y.moment] at hr
    linarith only [hr]
  linarith only [aux,hδ']

end Duality
end EuclideanRange.Laws

namespace EuclideanRange.Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

/-!
# Prescribed marginals and quadratic costs
-/

/-- A Borel probability measure on the product with specified marginals. -/
structure Coupling (μ ν : Measure E) (γ : Measure (E × E)) : Prop where
  prob : IsProbabilityMeasure γ
  first : γ.map Prod.fst = μ
  second : γ.map Prod.snd = ν

def costValues (μ ν : Measure E) : Set ℝ :=
  {r | ∃ γ : Measure (E × E), Coupling μ ν γ ∧ (∫ z, ‖z.1-z.2‖^2 ∂γ) = r}

def wassersteinSq (μ ν : Measure E) : ℝ := sInf (costValues μ ν)

namespace Duality

variable [BorelSpace E] [FiniteDimensional ℝ E]
variable {L : C_c(E × E, ℝ) →ₚ[ℝ] ℝ}
variable (x : Centered μ V) (y : Centered ν U) (d : Dominated μ ν L)
include x y d

lemma separated (a b : BoundedContinuousFunction E ℝ) :
    (∫ z, a z.1 + b z.2 ∂RealRMK.rieszMeasure L) =
    (∫ u, a u ∂μ) + (∫ v, b v ∂ν) := by
  letI := x.prob
  letI := y.prob
  letI := finite x y d
  let f (z : E × E) := a z.1 + b z.2
  have hcont : Continuous f :=
    (a.continuous.comp continuous_fst).add (b.continuous.comp continuous_snd)
  have hi : Integrable f (RealRMK.rieszMeasure L) :=
    ((a.integrable ((RealRMK.rieszMeasure L).map Prod.fst)).comp_measurable measurable_fst).add
      ((b.integrable ((RealRMK.rieszMeasure L).map Prod.snd)).comp_measurable measurable_snd)
  have hm (z : E × E) : |f z| ≤ ‖a‖ + ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (add_le_add (a.norm_coe_le_norm _) (b.norm_coe_le_norm _))
  apply le_antisymm
  · have hu := bound x y d hcont hi (fun z => (abs_le.mp (hm z)).1)
      (a.integrable μ) (b.integrable ν) (show (0:ℝ) ≤ 0 from le_rfl)
      (fun u v => by simp [f])
    simpa [f] using hu
  · have hl := bound x y d hcont.neg hi.neg (M := ‖a‖ + ‖b‖)
      (fun z => neg_le_neg (abs_le.mp (hm z)).2)
      (a.integrable μ).neg (b.integrable ν).neg (show (0:ℝ) ≤ 0 from le_rfl)
      (fun u v => by simp only [Pi.neg_apply,f,zero_mul,sub_zero]; linarith)
    simp only [Pi.neg_apply,integral_neg,zero_mul,sub_zero] at hl
    change _ ≤ ∫ z, f z ∂RealRMK.rieszMeasure L
    linarith

theorem marginals : Coupling μ ν (RealRMK.rieszMeasure L) := by
  letI := x.prob
  letI := y.prob
  letI := finite x y d
  have h₁ : (RealRMK.rieszMeasure L).map Prod.fst = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro a
    rw [integral_map measurable_fst.aemeasurable a.continuous.aestronglyMeasurable]
    simpa using separated x y d a 0
  have h₂ : (RealRMK.rieszMeasure L).map Prod.snd = ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro b
    rw [integral_map measurable_snd.aemeasurable b.continuous.aestronglyMeasurable]
    simpa using separated x y d 0 b
  refine ⟨⟨?_⟩,h₁,h₂⟩
  have hm := congrArg (fun p : Measure E => p univ) h₁
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hm

end Duality

namespace Coupling

variable {γ : Measure (E × E)}
variable (c : Coupling μ ν γ)
include c

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma marginal {a b : E → ℝ} (ha : Integrable a μ) (hb : Integrable b ν) :
    Integrable (fun z : E × E => a z.1 + b z.2) γ ∧
    (∫ z, a z.1 + b z.2 ∂γ) = (∫ u, a u ∂μ) + ∫ v, b v ∂ν := by
  rw [← c.first] at ha ⊢
  rw [← c.second] at hb ⊢
  have ha' : Integrable (fun z : E × E => a z.1) γ := ha.comp_measurable measurable_fst
  have hb' : Integrable (fun z : E × E => b z.2) γ := hb.comp_measurable measurable_snd
  refine ⟨ha'.add hb',?_⟩
  rw [integral_add ha' hb',integral_map measurable_fst.aemeasurable ha.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable]

lemma cost_integrable [BorelSpace E] [SecondCountableTopology E] (x : Centered μ V) (y : Centered ν U) :
    Integrable (fun z : E × E => ‖z.1-z.2‖^2) γ := by
  have hi := (c.marginal x.second y.second).1.const_mul (2:ℝ)
  have hc : Continuous (fun z : E × E => ‖z.1-z.2‖^2) :=
    (continuous_fst.sub continuous_snd).norm.pow 2
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all γ ?_)
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),quad,quad,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hh := norm_sub_le z.1 z.2
  nlinarith [norm_nonneg (z.1-z.2),sq_nonneg (‖z.1‖-‖z.2‖)]

theorem dual_le [BorelSpace E] [SecondCountableTopology E] (x : Centered μ V) (y : Centered ν U) :
    transportSq μ ν ≤ ∫ z, ‖z.1-z.2‖^2 ∂γ := by
  have h : (V+U-(∫ z, ‖z.1-z.2‖^2 ∂γ))/2 ≤ cross μ ν := by
    apply le_csInf (x.dual_nonempty y)
    rintro _ ⟨a,b,ha,hb,h,rfl⟩
    obtain ⟨hq,hq'⟩ := c.marginal x.second y.second
    obtain ⟨hm,hm'⟩ := c.marginal ha hb
    have hp : ∀ z : E × E, quad z.1 + quad z.2 - 2*(a z.1+b z.2) ≤ ‖z.1-z.2‖^2 := by
      intro z
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_comm z.1 z.2,quad,quad]
      linarith only [h z.1 z.2]
    have he := integral_mono (hq.sub (hm.const_mul 2)) (c.cost_integrable x y) hp
    simp only [Pi.sub_apply] at he
    rw [integral_sub hq (hm.const_mul 2),integral_const_mul,hq',hm',x.moment,y.moment] at he
    linarith
  rw [x.cost y]
  linarith

end Coupling

end EuclideanRange.Laws

namespace EuclideanRange.Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

/-!
# The minimum over couplings and the Euclidean range theorem
-/

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Quadratic Kantorovich duality, including attainment on the coupling side. -/
theorem Centered.minimum (x : Centered μ V) (y : Centered ν U) :
    IsLeast (costValues μ ν) (transportSq μ ν) := by
  obtain ⟨L,d⟩ := Duality.extend x y
  let γ := RealRMK.rieszMeasure L
  have c : Coupling μ ν γ := Duality.marginals x y d
  constructor
  · refine ⟨γ,c,le_antisymm ?_ (c.dual_le x y)⟩
    have hc : Continuous (fun z : E × E => ‖z.1-z.2‖^2) :=
      (continuous_fst.sub continuous_snd).norm.pow 2
    have he (u v : E) : ‖u-v‖^2 ≤ quad u + quad v - 2*⟪u,v⟫ := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_comm u v,quad,quad]
      apply le_of_eq
      ring
    exact Duality.bound x y d hc (c.cost_integrable x y)
      (M := 0) (fun z => by rw [neg_zero]; exact sq_nonneg _)
      x.second y.second (by norm_num : (0:ℝ) ≤ 2) he
  · rintro _ ⟨ρ,hρ,rfl⟩
    exact hρ.dual_le x y

theorem Centered.wasserstein_eq (x : Centered μ V) (y : Centered ν U) :
    wassersteinSq μ ν = transportSq μ ν :=
  (x.minimum y).csInf_eq

variable [CompleteSpace E] {h : ℝ}

/-- The range using only the infimum over Borel probability couplings. -/
def couplingRange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [CompleteSpace E] (V U h : ℝ) : Set ℝ :=
  {z | ∃ μ ν : Measure E, Centered μ V ∧ Centered ν U ∧
     wassersteinSq μ ν = V+U-2*h ∧ zeta μ ν = z}

theorem coupling_range (hd : 2 ≤ Module.finrank ℝ E) (d : Interior V U h) :
    couplingRange E V U h = Icc (lower V U h) (upper V U h) := by
  rw [← full_range hd d]
  ext z
  constructor
  · rintro ⟨μ,ν,x,y,hc,hz⟩
    rw [x.wasserstein_eq y] at hc
    exact ⟨μ,ν,⟨x,y,hc⟩,hz⟩
  · rintro ⟨μ,ν,⟨x,y,hc⟩,hz⟩
    exact ⟨μ,ν,x,y,(x.wasserstein_eq y).trans hc,hz⟩

theorem coupling_prescribed (hd : 2 ≤ Module.finrank ℝ E) {a : ℝ} {u : E}
    (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V) :
    {z | ∃ ν : Measure E, Centered (firstLaw a u) V ∧ Centered ν U ∧
       wassersteinSq (firstLaw a u) ν = V+U-2*h ∧ zeta (firstLaw a u) ν = z} =
       Icc (lower V U h) (upper V U h) := by
  rw [← prescribed_first hd d ha hv]
  ext z
  constructor
  · rintro ⟨ν,x,y,hc,hz⟩
    rw [x.wasserstein_eq y] at hc
    exact ⟨ν,⟨x,y,hc⟩,hz⟩
  · rintro ⟨ν,⟨x,y,hc⟩,hz⟩
    exact ⟨ν,x,y,(x.wasserstein_eq y).trans hc,hz⟩

theorem coupling_atoms (hd : 2 ≤ Module.finrank ℝ E) {a z : ℝ} {u : E}
    (d : Interior V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V)
    (hz : z ∈ Icc (lower V U h) (upper V U h)) :
    ∃ P : Pair E, P.a = a ∧ P.u = u ∧ P.left = firstLaw a u ∧
      Centered P.left V ∧ Centered P.right U ∧
      wassersteinSq P.left P.right = V+U-2*h ∧ zeta P.left P.right = z := by
  obtain ⟨P,he,he',hl,⟨x,y,hc⟩,hh⟩ := realize_atoms hd d ha hv hz
  exact ⟨P,he,he',hl,x,y,(x.wasserstein_eq y).trans hc,hh⟩

end EuclideanRange.Laws

namespace EuclideanRange.Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

/-!
# Feasibility and the two boundary cases
-/

variable {h z : ℝ}

/-- The full closed domain of moment and transport data in dimension at least two. -/
structure Data (V U h : ℝ) : Prop where
  hv : 0 ≤ V
  hu : 0 ≤ U
  hh : 0 ≤ h
  hi : h^2 ≤ V*U

namespace Data
variable (d : Data V U h)
include d

theorem maximal (he : h^2 = V*U) :
    lower V U h = |V-U|/2 ∧ upper V U h = |V-U|/2 := by
  have hn : ¬h < min V U := by
    intro ht
    obtain ⟨hv,hu⟩ := lt_min_iff.mp ht
    have hl := (mul_le_mul_of_nonneg_right hv.le d.hh).trans_lt
      (mul_lt_mul_of_pos_left hu (d.hh.trans_lt hv))
    linarith only [hl,he]
  rw [lower, if_neg hn,upper,he,show (V+U)^2-4*(V*U) = (V-U)^2 by ring,Real.sqrt_sq_eq_abs]
  exact ⟨rfl,rfl⟩

theorem zero (he : h = 0) :
    lower V U h = (V+U)/2 ∧ upper V U h = (V+U)/2 := by
  subst h
  have hv := d.hv
  have hu := d.hu
  constructor
  · unfold lower
    split
    next h =>
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
      rw [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_div_cancel_right₀ _ (mul_pos h₁ h₂).ne']
      ring
    next h =>
      rw [not_lt,min_le_iff] at h
      rcases h with h|h
      · rw [h.antisymm hv,zero_sub,abs_neg,abs_of_nonneg hu,zero_add]
      · rw [h.antisymm hu,sub_zero,abs_of_nonneg hv,add_zero]
  · rw [upper, zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Real.sqrt_sq (add_nonneg hv hu)]

lemma cases : Interior V U h ∨ lower V U h = upper V U h := by
  rcases d.hh.eq_or_lt with h₀|h₀
  · exact Or.inr ((d.zero h₀.symm).1.trans (d.zero h₀.symm).2.symm)
  rcases d.hi.eq_or_lt with hp|hp
  · exact Or.inr ((d.maximal hp).1.trans (d.maximal hp).2.symm)
  have hm := lt_trans (sq_pos_of_pos h₀) hp
  exact Or.inl ⟨pos_of_mul_pos_left hm d.hu,pos_of_mul_pos_right hm d.hv,h₀,hp⟩

end Data

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] in
lemma vector_of_moment (hd : 2 ≤ Module.finrank ℝ E) (hv : 0 ≤ V) :
    ∃ w : E, ⟪w,w⟫ = V := by
  have hp : 0 < Module.finrank ℝ E := by omega
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  obtain ⟨w,hw,_⟩ := orthogonal_unit hd hu
  refine ⟨Real.sqrt V • w,?_⟩
  rw [real_inner_smul_left,real_inner_smul_right,hw,mul_one,← sq,Real.sq_sqrt hv]

omit [MeasurableSpace E] in
lemma matched_pair (hd : 2 ≤ Module.finrank ℝ E) {a : ℝ} {u : E}
    (d : Data V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V) :
    ∃ P : Pair E, P.a = a ∧ P.u = u ∧ P.V = V ∧ P.U = U ∧ P.H = h ∧ P.K = 1 := by
  have hm : h^2 ≤ ⟪u,u⟫ * (a*U) := by
    apply d.hi.trans
    rw [← hv]
    exact le_of_eq (by ring)
  have hve : ∃ v : E, ⟪u,v⟫ = h ∧ ⟪v,v⟫ = a*U := by
    by_cases hu : u = 0
    · obtain ⟨v,hv'⟩ := vector_of_moment hd (mul_nonneg ha.le d.hu)
      rw [hu,inner_zero_left,zero_mul] at hm
      refine ⟨v,?_,hv'⟩
      rw [hu,inner_zero_left]
      nlinarith
    · obtain ⟨w,hw,ho⟩ := orthogonal_unit hd hu
      exact orthogonal_choice (real_inner_self_pos.mpr hu) hw ho hm
  obtain ⟨v,hh,hq⟩ := hve
  have hab : a*a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  let P : Pair E := ⟨a,a⁻¹,u,v,ha,inv_pos.mpr ha,hab.ge,hh.symm ▸ d.hh⟩
  refine ⟨P,rfl,rfl,hv,?_,hh,hab⟩
  change a⁻¹*⟪v,v⟫ = U
  rw [hq,inv_mul_cancel_left₀ ha.ne']

variable [BorelSpace E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem cost_data (x : Centered μ V) (y : Centered ν U)
    (hc : wassersteinSq μ ν = V+U-2*h) : Data V U h := by
  rw [x.wasserstein_eq y,x.cost y] at hc
  have he : cross μ ν = h := by linarith only [hc]
  rw [← he]
  exact ⟨x.moment_nonneg,y.moment_nonneg,x.cross_nonneg y,x.cross_sq y⟩

theorem closed_atoms (hd : 2 ≤ Module.finrank ℝ E) {a : ℝ} {u : E}
    (d : Data V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V)
    (hz : z ∈ Icc (lower V U h) (upper V U h)) :
    ∃ P : Pair E, P.a = a ∧ P.u = u ∧ P.left = firstLaw a u ∧
      Centered P.left V ∧ Centered P.right U ∧
      wassersteinSq P.left P.right = V+U-2*h ∧ zeta P.left P.right = z := by
  rcases d.cases with hi|he
  · exact coupling_atoms hd hi ha hv hz
  obtain ⟨P,ha',hu',hV,hU,hH,_⟩ := matched_pair hd d ha hv
  have x : Centered P.left V := hV ▸ P.left_centered
  have y : Centered P.right U := hU ▸ P.right_centered
  have hc : transportSq P.left P.right = V+U-2*h := by
    rw [P.primal_dual,P.wSq_eq,hV,hU,hH]
  have hl := law_bounds (show admissible P.left P.right V U h from ⟨x,y,hc⟩)
  rw [he,Icc_self,mem_singleton_iff] at hl hz
  exact ⟨P,ha',hu',by rw [Pair.left,ha',hu'],x,y,(x.wasserstein_eq y).trans hc,hl.trans hz.symm⟩

theorem closed_prescribed (hd : 2 ≤ Module.finrank ℝ E) {a : ℝ} {u : E}
    (d : Data V U h) (ha : 0 < a) (hv : a*⟪u,u⟫ = V) :
    {z | ∃ ν : Measure E, Centered (firstLaw a u) V ∧ Centered ν U ∧
       wassersteinSq (firstLaw a u) ν = V+U-2*h ∧ zeta (firstLaw a u) ν = z} =
       Icc (lower V U h) (upper V U h) := by
  ext z
  constructor
  · rintro ⟨ν,x,y,hc,rfl⟩
    rw [x.wasserstein_eq y] at hc
    exact law_bounds ⟨x,y,hc⟩
  · intro hz
    obtain ⟨P,_,_,hl,x,y,hc,he⟩ := closed_atoms hd d ha hv hz
    exact ⟨P.right,hl ▸ x,y,hl ▸ hc,hl ▸ he⟩

theorem closed_range (hd : 2 ≤ Module.finrank ℝ E) (d : Data V U h) :
    couplingRange E V U h = Icc (lower V U h) (upper V U h) := by
  ext z
  constructor
  · rintro ⟨μ,ν,x,y,hc,rfl⟩
    rw [x.wasserstein_eq y] at hc
    exact law_bounds ⟨x,y,hc⟩
  · intro hz
    obtain ⟨u,hu⟩ := vector_of_moment hd d.hv
    obtain ⟨P,_,_,_,x,y,hc,he⟩ := closed_atoms hd d zero_lt_one
      ((one_mul ⟪u,u⟫).trans hu) hz
    exact ⟨P.left,P.right,x,y,hc,he⟩

theorem feasible_iff (hd : 2 ≤ Module.finrank ℝ E) :
    (couplingRange E V U h).Nonempty ↔ Data V U h := by
  constructor
  · rintro ⟨z,μ,ν,x,y,hc,_⟩
    exact cost_data x y hc
  · intro d
    obtain ⟨u,hu⟩ := vector_of_moment hd d.hv
    obtain ⟨P,_,_,hV,hU,hH,_⟩ := matched_pair hd d zero_lt_one ((one_mul ⟪u,u⟫).trans hu)
    have x : Centered P.left V := hV ▸ P.left_centered
    have y : Centered P.right U := hU ▸ P.right_centered
    refine ⟨_,P.left,P.right,x,y,?_,rfl⟩
    rw [x.wasserstein_eq y,P.primal_dual,P.wSq_eq,hV,hU,hH]

end EuclideanRange.Laws

namespace EuclideanRange.Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] {μ ν : Measure E} {V U : ℝ}

/-!
# The sharp interval when only the sum of the variances is prescribed
-/

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace E]

/-- A sharp remainder in the order-two comparison, with no restriction on dimension. -/
theorem Centered.remainder (x : Centered μ V) (y : Centered ν U) (hp : 0 < V+U) :
    let w := wassersteinSq μ ν
    w/4 + w^2/(4*(2*(V+U)-w)) ≤ zeta μ ν := by
  dsimp
  rw [x.wasserstein_eq y,x.cost y]
  have ht := x.cross_nonneg y
  have hd : 0 < V+U+2*cross μ ν := by positivity
  have hr := div_pos hp hd
  refine le_trans (le_of_eq ?_) (x.weighted y hr hr)
  rw [show 2*(V+U)-(V+U-2*cross μ ν) = V+U+2*cross μ ν by ring]
  field_simp
  ring

def sumRange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [CompleteSpace E] (S w : ℝ) : Set ℝ :=
  {z | ∃ V U : ℝ, V+U = S ∧ z ∈ couplingRange E V U ((S-w)/2)}

variable {S w : ℝ}

lemma equal_moments (hp : 0 < S) (hw : w ∈ Icc 0 S) :
    lower (S/2) (S/2) ((S-w)/2) = w/4 + w^2/(4*(2*S-w)) := by
  unfold lower
  rw [min_self]
  rcases hw.1.eq_or_lt with h|h
  · rw [← h,if_neg (by simp)]
    simp
  · rw [if_pos (by linarith : (S-w)/2 < S/2)]
    have ht : 0 < 2*S-w := by linarith only [hw.2,hp]
    rw [show S/2*(S/2)-((S-w)/2)^2 = w*(2*S-w)/4 by ring]
    generalize hd : 2*S-w = D
    rw [hd] at ht
    field_simp
    rw [← hd]
    ring

theorem sum_range (hd : 2 ≤ Module.finrank ℝ E) (hp : 0 < S) (hw : w ∈ Icc 0 S) :
    sumRange E S w = Icc (w/4 + w^2/(4*(2*S-w))) (Real.sqrt (w*(2*S-w))/2) := by
  have upper_eq {V U : ℝ} (he : V+U = S) :
      upper V U ((S-w)/2) = Real.sqrt (w*(2*S-w))/2 := by
    rw [upper,he,show S^2 - 4*((S-w)/2)^2 = w*(2*S-w) by ring]
  ext z
  constructor
  · rintro ⟨V,U,hs,μ,ν,x,y,hc,rfl⟩
    have hr := x.remainder y (by linarith only [hp,hs])
    have hu := x.universal_upper y
    have he : wassersteinSq μ ν = w := by linarith only [hs,hc]
    rw [x.wasserstein_eq y,x.cost y] at hc
    rw [he,hs] at hr
    rw [show cross μ ν = (S-w)/2 by linarith only [hc],upper_eq hs] at hu
    exact ⟨hr,hu⟩
  · intro hz
    have hs : S/2+S/2 = S := by ring
    have hf : Data (S/2) (S/2) ((S-w)/2) := by
      refine ⟨by linarith,by linarith,by linarith only [hw.2],?_⟩
      nlinarith only [mul_nonneg hw.1 (sub_nonneg.mpr hw.2),sq_nonneg w]
    refine ⟨S/2,S/2,hs,?_⟩
    rw [closed_range hd hf,equal_moments hp hw,upper_eq hs]
    exact hz

end EuclideanRange.Laws

#print axioms EuclideanRange.test_iff_taylor
#print axioms EuclideanRange.hinge_admissible
#print axioms EuclideanRange.Pair.moments
#print axioms EuclideanRange.Pair.centered
#print axioms EuclideanRange.Pair.transport
#print axioms EuclideanRange.Pair.Plan.sharp
#print axioms EuclideanRange.Pair.stationarity
#print axioms EuclideanRange.Pair.orthogonal
#print axioms EuclideanRange.Pair.binary_formula
#print axioms EuclideanRange.value_continuous
#print axioms EuclideanRange.value_strict
#print axioms EuclideanRange.Interior.scalar_interval
#print axioms EuclideanRange.Interior.strict
#print axioms EuclideanRange.Pair.bounds
#print axioms EuclideanRange.with_direction
#print axioms EuclideanRange.fixed_binary_range
#print axioms EuclideanRange.Pair.endpoint_upper
#print axioms EuclideanRange.Pair.endpoint_lower
#print axioms EuclideanRange.Pair.unique_parameter
#print axioms EuclideanRange.Potential.separation
#print axioms EuclideanRange.Interior.tangent
#print axioms EuclideanRange.Laws.Centered.universal_lower
#print axioms EuclideanRange.Laws.Centered.universal_upper
#print axioms EuclideanRange.Pair.zeta_eq
#print axioms EuclideanRange.Pair.dual_cross
#print axioms EuclideanRange.Pair.primal_dual
#print axioms EuclideanRange.Laws.law_bounds
#print axioms EuclideanRange.Laws.realize_atoms
#print axioms EuclideanRange.Laws.prescribed_first
#print axioms EuclideanRange.Laws.full_range
#print axioms EuclideanRange.Laws.Duality.extend
#print axioms EuclideanRange.Laws.Duality.bound
#print axioms EuclideanRange.Laws.Duality.marginals
#print axioms EuclideanRange.Laws.Coupling.dual_le
#print axioms EuclideanRange.Laws.Centered.minimum
#print axioms EuclideanRange.Laws.Centered.wasserstein_eq
#print axioms EuclideanRange.Laws.coupling_range
#print axioms EuclideanRange.Laws.coupling_prescribed
#print axioms EuclideanRange.Laws.coupling_atoms
#print axioms EuclideanRange.Laws.Centered.cross_nonneg
#print axioms EuclideanRange.Laws.Centered.cross_sq
#print axioms EuclideanRange.Laws.Data.maximal
#print axioms EuclideanRange.Laws.Data.zero
#print axioms EuclideanRange.Laws.cost_data
#print axioms EuclideanRange.Laws.closed_atoms
#print axioms EuclideanRange.Laws.closed_prescribed
#print axioms EuclideanRange.Laws.closed_range
#print axioms EuclideanRange.Laws.feasible_iff
#print axioms EuclideanRange.Laws.Centered.remainder
#print axioms EuclideanRange.Laws.equal_moments
#print axioms EuclideanRange.Laws.sum_range
