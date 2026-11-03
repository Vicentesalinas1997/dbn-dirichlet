import C0.FixedBranchContour
import C0.FiniteFourier
import C0.UniformC0Shift
import C0.UniformC0Integral
import C0.UniformC0Elementary
import C0.UniformC0LogBound

/-!
# Contour estimate for the leading coefficient

This module transfers the finite cotangent majorant to the midpoint contour
of a fixed branch and combines it with the shifted-Gaussian comparison.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.FixedBranchContour
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.UniformC0Elementary
open DirichletHeat.C0.UniformC0Integral
open DirichletHeat.C0.UniformC0LogBound
open DirichletHeat.C0.UniformC0Shift

namespace DirichletHeat.C0.UniformC0Contour

private def realGauss (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2)

private theorem sqrt_two_reciprocal_identity :
    Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  field_simp [hs]
  nlinarith [hsq]

private theorem lineDirection_re_value :
    lineDirection.re = 1 / Real.sqrt 2 := by
  have harg : Complex.I * (Real.pi : ℂ) / 4 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  calc
    lineDirection.re = Real.cos (Real.pi / 4) := by
      unfold lineDirection
      rw [harg, Complex.exp_ofReal_mul_I_re]
    _ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    _ = 1 / Real.sqrt 2 := sqrt_two_reciprocal_identity

private theorem lineDirection_im_value :
    lineDirection.im = 1 / Real.sqrt 2 := by
  have harg : Complex.I * (Real.pi : ℂ) / 4 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  calc
    lineDirection.im = Real.sin (Real.pi / 4) := by
      unfold lineDirection
      rw [harg, Complex.exp_ofReal_mul_I_im]
    _ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    _ = 1 / Real.sqrt 2 := sqrt_two_reciprocal_identity

private theorem shifted_saddle_gaussian_norm (m : ℕ) (hm : 0 < m)
    (s u : ℝ) :
    ‖Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
        ((s : ℂ) + lineDirection * (u : ℂ)) ^ 2)‖ =
      Real.exp (Real.pi * s ^ 2 / (m : ℝ)) *
        realGauss (2 * Real.pi / (m : ℝ)) (u + s / Real.sqrt 2) := by
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  let w : ℂ := (s : ℂ) + lineDirection * (u : ℂ)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hwre : w.re = s + u / Real.sqrt 2 := by
    dsimp [w]
    simp [Complex.mul_re, lineDirection_re_value]
    ring
  have hwim : w.im = u / Real.sqrt 2 := by
    dsimp [w]
    simp [Complex.mul_im, lineDirection_im_value]
    field_simp [hsqrt]
  have hw2im : (w ^ 2).im = 2 * (s + u / Real.sqrt 2) * (u / Real.sqrt 2) := by
    rw [pow_two]
    simp [Complex.mul_im, hwre, hwim]
    ring
  have hcoef : (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) =
      (q : ℂ) * Complex.I := by
    dsimp [q]
    push_cast
    field_simp [hmC]
  have hre : Complex.re ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * w ^ 2) =
      -q * (w ^ 2).im := by
    rw [hcoef]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hreal : Complex.re ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * w ^ 2) =
      Real.pi * s ^ 2 / (m : ℝ) - q * (u + s / Real.sqrt 2) ^ 2 := by
    rw [hre, hw2im]
    dsimp [q]
    have hsqrtSq : Real.sqrt 2 ^ 2 = 2 :=
      Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp [hsqrt]
      nlinarith [hsqrtSq]
    have hdiv (x : ℝ) : x / Real.sqrt 2 = x * Real.sqrt 2 / 2 := by
      calc
        x / Real.sqrt 2 = x * (1 / Real.sqrt 2) := by ring
        _ = x * (Real.sqrt 2 / 2) := by rw [hinv]
        _ = x * Real.sqrt 2 / 2 := by ring
    rw [hdiv u, hdiv s]
    field_simp [hmR]
    ring_nf
    rw [hsqrtSq]
    ring
  rw [Complex.norm_exp, hreal]
  dsimp [realGauss]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem lineDirection_norm_eq_one : ‖lineDirection‖ = 1 := by
  unfold lineDirection
  rw [Complex.norm_exp]
  simp

private theorem contour_prefactor_norm (m : ℕ) (hm : 0 < m) :
    ‖-(lineDirection / (2 * (Real.pi : ℂ) * Complex.I))‖ =
      1 / (2 * Real.pi) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_neg, norm_div, lineDirection_norm_eq_one, hden]

private theorem midpoint_center_is_not_integer (M : ℕ) :
    ((M : ℝ) + 1 / 2) ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
  apply DirichletHeat.C0.GaussianFourierSum.real_not_integer_of_between_consecutive_ints
    (M : ℤ) ((M : ℝ) + 1 / 2)
  · norm_num
  · norm_num

/-- The fixed midpoint contour is bounded by the full Gaussian convolution
of the cotangent majorant. The branch shift is allowed to have either sign;
the evenness comparison in `UniformC0Shift` handles both cases. -/
private theorem fixed_midpoint_contour_norm_le (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (δ s : ℝ)
    (hcenter : δ + s = (M : ℝ) + 1 / 2) (hs : |s| ≤ 1 / 2) :
    ‖fixedGaussianShiftContour m (cotangentKernel m
        (fun k => χ (k : ZMod m))) (δ : ℂ) s‖ ≤
      (Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi) *
        (∫ x in Set.Ioi (0 : ℝ),
          gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  let b : ℝ := s / Real.sqrt 2
  let C : ℝ := Real.exp (Real.pi * s ^ 2 / (m : ℝ))
  let W : ℕ → ℂ := fun k => χ (k : ZMod m)
  let f : ℝ → ℂ := fun u => fixedGaussianShiftIntegrand m
    (cotangentKernel m W) (δ : ℂ) s u
  let majorant : ℝ → ℝ := fun u => C *
    (omega m (|u| / Real.sqrt 2) * realGauss q (u + b))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 < q := by dsimp [q]; positivity
  have hcenter' : δ + s = (M : ℝ) + 1 / 2 := hcenter
  have hcross : δ + s ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    rw [hcenter]
    exact midpoint_center_is_not_integer M
  have hfInt : Integrable f := by
    dsimp [f, W]
    exact fixedGaussianShiftIntegrand_integrable m hm
      (fun k => χ (k : ZMod m)) δ s hcross
  have hshiftInt : Integrable (fun u : ℝ =>
      omega m (|u| / Real.sqrt 2) * realGauss q (u + b)) := by
    convert (omega_shifted_gaussian_integrable m q b hq) using 1
    funext u
    rfl
  have hmajorInt : Integrable majorant := by
    dsimp [majorant]
    exact hshiftInt.const_mul C
  have hpoint : ∀ u : ℝ, ‖f u‖ ≤ majorant u := by
    intro u
    let x : ℂ := ((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ)
    have hkernel : ‖cotangentKernel m W x‖ ≤ omega m (|u| / Real.sqrt 2) := by
      have him : x.im = u / Real.sqrt 2 := by
        dsimp [x]
        simp [Complex.mul_im, lineDirection_im_value]
        ring
      have himabs : |x.im| = |u| / Real.sqrt 2 := by
        rw [him, abs_div, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
      have hraw := midpoint_cotangent_kernel_norm_le_omega m M hm χ u
      change ‖cotangentKernel m (fun k => χ (k : ZMod m)) x‖ ≤
        omega m |x.im| at hraw
      rw [himabs] at hraw
      exact hraw
    have hcenterC : (δ : ℂ) + (s : ℂ) =
        (((M : ℝ) + 1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, hcenter]
    have hcenterCsum : ((δ + s : ℝ) : ℂ) =
        (((M : ℝ) + 1 / 2 : ℝ) : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ)) hcenter
    have harg : ((s : ℂ) + lineDirection * (u : ℂ)) = x - (δ : ℂ) := by
      calc
        (s : ℂ) + lineDirection * (u : ℂ) =
            ((δ + s : ℝ) : ℂ) + lineDirection * (u : ℂ) - (δ : ℂ) := by
          push_cast
          ring
        _ = (((M : ℝ) + 1 / 2 : ℝ) : ℂ) +
            lineDirection * (u : ℂ) - (δ : ℂ) := by rw [hcenterCsum]
        _ = x - (δ : ℂ) := by rfl
    have hkernelArg : (δ : ℂ) + (s : ℂ) + lineDirection * (u : ℂ) = x := by
      calc
        (δ : ℂ) + (s : ℂ) + lineDirection * (u : ℂ) =
            (((M : ℝ) + 1 / 2 : ℝ) : ℂ) +
              lineDirection * (u : ℂ) := by rw [hcenterC]
        _ = x := rfl
    have hgauss := shifted_saddle_gaussian_norm m hm s u
    have hprod : ‖f u‖ = C *
        realGauss q (u + b) *
          ‖cotangentKernel m W x‖ := by
      dsimp [f, fixedGaussianShiftIntegrand, W]
      rw [norm_mul]
      rw [hgauss]
      rw [hkernelArg]
    have hgaussNonneg : 0 ≤ realGauss q (u + b) := by
      dsimp [realGauss]
      positivity
    have hCNonneg : 0 ≤ C := by dsimp [C]; positivity
    have hΩNonneg : 0 ≤ omega m (|u| / Real.sqrt 2) :=
      le_trans (norm_nonneg _) hkernel
    calc
      ‖f u‖ = C * realGauss q (u + b) *
          ‖cotangentKernel m W x‖ := hprod
      _ ≤ C * realGauss q (u + b) * omega m (|u| / Real.sqrt 2) := by
        exact mul_le_mul_of_nonneg_left hkernel
          (mul_nonneg hCNonneg hgaussNonneg)
      _ = majorant u := by dsimp [majorant]; ring
  have hnormInt : Integrable (fun u : ℝ => ‖f u‖) := hfInt.norm
  have hIntBound : (∫ u : ℝ, ‖f u‖) ≤ ∫ u : ℝ, majorant u :=
    integral_mono_ae hnormInt hmajorInt (Filter.Eventually.of_forall hpoint)
  have hnormIntegral : ‖∫ u : ℝ, f u‖ ≤ ∫ u : ℝ, ‖f u‖ :=
    norm_integral_le_integral_norm f
  have hcontour : ‖fixedGaussianShiftContour m
      (cotangentKernel m W) (δ : ℂ) s‖ =
      ‖-(lineDirection / (2 * (Real.pi : ℂ) * Complex.I))‖ *
        ‖∫ u : ℝ, f u‖ := by
    simp [fixedGaussianShiftContour, f]
  have hraw : ‖fixedGaussianShiftContour m
      (cotangentKernel m W) (δ : ℂ) s‖ ≤
      (1 / (2 * Real.pi)) * (C *
        (∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
          realGauss q (u + b))) := by
    rw [hcontour, contour_prefactor_norm m hm]
    calc
      (1 / (2 * Real.pi)) * ‖∫ u : ℝ, f u‖ ≤
          (1 / (2 * Real.pi)) * ∫ u : ℝ, ‖f u‖ :=
        mul_le_mul_of_nonneg_left hnormIntegral (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ u : ℝ, majorant u :=
        mul_le_mul_of_nonneg_left hIntBound (by positivity)
      _ = (1 / (2 * Real.pi)) *
          (C * ∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
            realGauss q (u + b)) := by
        simp only [majorant, integral_const_mul]
  have hconv := omega_shifted_gaussian_full_le_centered m hm q b hq
  have hconv' : (∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
      realGauss q (u + b)) ≤
      2 * (∫ x in Set.Ioi (0 : ℝ),
        gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
    have hcenterFull := omega_center_full_eq_halfline m hm q hq
    have hcenterFull' : (∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
        realGauss q u) = ∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x := by
      simpa [realGauss, gauss] using hcenterFull
    have hhalf : (∫ x in Set.Ioi (0 : ℝ),
        omegaCenter m q x) = 2 * (∫ x in Set.Ioi (0 : ℝ),
          gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
      rw [show (fun x : ℝ => omegaCenter m q x) =
        fun x => 2 * (gaussianDensity m x * omega m (x / Real.sqrt 2)) by
          funext x
          simp [omegaCenter, gaussianDensity, gauss, q,
            mul_comm, mul_assoc]]
      rw [integral_const_mul]
    have hconvR : (∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
        realGauss q (u + b)) ≤
        ∫ u : ℝ, omega m (|u| / Real.sqrt 2) * realGauss q u := by
      simpa [realGauss, gauss, q] using hconv
    rw [hcenterFull', hhalf] at hconvR
    exact hconvR
  have hsquare : s ^ 2 ≤ (1 / 2) ^ 2 := by
    rcases abs_le.mp hs with ⟨hslower, hsupper⟩
    nlinarith [sq_nonneg (s + 1 / 2), sq_nonneg (s - 1 / 2)]
  have hC : C ≤ Real.exp (Real.pi / (4 * (m : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hmRpos : 0 < (m : ℝ) := hmR
    have hsquare' : s ^ 2 ≤ (4 : ℝ)⁻¹ := by nlinarith [hsquare]
    rw [show Real.pi / (4 * (m : ℝ)) =
      (Real.pi / 4) / (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsquare' Real.pi_pos.le) hmRpos.le
  have hCNonneg : 0 ≤ C := by dsimp [C]; positivity
  have hfinal := calc
      ‖fixedGaussianShiftContour m (cotangentKernel m W)
          (δ : ℂ) s‖ ≤ (1 / (2 * Real.pi)) *
            (C * (∫ u : ℝ, omega m (|u| / Real.sqrt 2) *
              realGauss q (u + b))) := hraw
      _ ≤ (1 / (2 * Real.pi)) * (C *
            (2 * (∫ x in Set.Ioi (0 : ℝ),
              gaussianDensity m x * omega m (x / Real.sqrt 2)))) := by
        exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hconv' hCNonneg) (by positivity)
      _ ≤ (Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi) *
            (∫ x in Set.Ioi (0 : ℝ),
              gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
          have hI : 0 ≤ (∫ x in Set.Ioi (0 : ℝ),
              gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
            apply integral_nonneg_of_ae
            filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
            have hx0 : 0 < x := by simpa using hx
            apply mul_nonneg (Real.exp_pos _).le
            unfold omega
            apply add_nonneg
            · positivity
            · apply mul_nonneg (by norm_num)
              apply Finset.sum_nonneg
              intro j hj
              dsimp [omegaTerm]
              positivity
          have hcoef : (1 / (2 * Real.pi)) * (C * 2) ≤
              Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi := by
            rw [show (1 / (2 * Real.pi)) * (C * 2) = C / Real.pi by
              field_simp [ne_of_gt Real.pi_pos]]
            exact div_le_div_of_nonneg_right hC (le_of_lt Real.pi_pos)
          nlinarith [hI, hcoef]
  exact hfinal

/-- On every fixed branch, the contour defining `J_m` satisfies the uniform
majorant bound. -/
theorem contourJ_norm_le_uniform (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (δ : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    ‖contourJ m (cotangentKernel m (fun k => χ (k : ZMod m)))
        (δ : ℂ)‖ ≤
      (Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi) *
        (∫ x in Set.Ioi (0 : ℝ),
          gaussianDensity m x * omega m (x / Real.sqrt 2)) := by
  let s : ℝ := (M : ℝ) + 1 / 2 - δ
  have hs : |s| ≤ 1 / 2 := by
    dsimp [s]
    rw [abs_le]
    constructor <;> linarith
  have hcenter : δ + s = (M : ℝ) + 1 / 2 := by dsimp [s]; ring
  have hcontour := fixed_midpoint_contour_norm_le m M hm χ δ s hcenter hs
  have hbranch := midpointContour_eq_contourJ_on_branch m M hm
    (fun k => χ (k : ZMod m)) δ hδ₀ hδ₁
  rw [← hbranch]
  exact hcontour

/-- The explicit uniform majorant from the manuscript, expressed using the
integral representation of `g_m`. -/
def uniformC0Bound (m : ℕ) : ℝ :=
  Real.exp (Real.pi / (4 * (m : ℝ))) *
    ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
      (2 * Real.sqrt 2 / Real.pi) *
        ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2))

/-- Substituting the explicit integral estimate into the midpoint sum gives
an explicit logarithmic upper bound for the contour majorant. -/
theorem uniformC0Bound_le_explicit_integral (m : ℕ) (hm : 0 < m) :
    uniformC0Bound m ≤
      Real.exp (Real.pi / (4 * (m : ℝ))) *
        ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
          (2 * Real.sqrt 2 / Real.pi) *
            (Real.sqrt Real.pi /
                (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (1 + Real.log (m : ℝ)) +
              Real.sqrt Real.pi /
                (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (Real.eulerMascheroniConstant + 2 * Real.log 2 +
                  Real.log (2 * Real.pi / (m : ℝ))) +
              Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi))) := by
  have hsum := (gIntegral_midpoint_sum m hm).trans
    (gIntegral_interval_explicit_bound m hm)
  have hcoeff : 0 ≤ 2 * Real.sqrt 2 / Real.pi := by positivity
  unfold uniformC0Bound
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hinside := add_le_add_left (mul_le_mul_of_nonneg_left hsum hcoeff)
    ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))))
  simpa [add_comm, add_left_comm, add_assoc] using hinside

private theorem sqrt_two_pi_div_m_eq (m : ℝ) (hm : 0 < m) :
    Real.sqrt (2 * Real.pi / m) =
      Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt m := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  field_simp [ne_of_gt hm]
  rw [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi),
    Real.sq_sqrt hm.le]
  <;> ring

/-- The normalized explicit estimate has the logarithmic form displayed in
Theorem 4.11 of the manuscript. -/
theorem uniformC0Bound_normalized_log (m : ℕ) (hm : 0 < m) :
    uniformC0Bound m / Real.sqrt (m : ℝ) ≤
      Real.exp (Real.pi / (4 * (m : ℝ))) *
        ((m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) +
          (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
              Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi +
          Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
            (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ))) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbound := uniformC0Bound_le_explicit_integral m hm
  have hroot := sqrt_two_pi_div_m_eq (m : ℝ) hmR
  have hcoeff1 : Real.sqrt Real.pi /
      (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) =
      Real.sqrt (m : ℝ) / (2 * Real.sqrt 2) := by
    rw [hroot]
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    have htwo : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hmSqrt : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hmR)
    field_simp [hpi, htwo, hmSqrt]
    <;> ring
  have hcoeff2 : Real.sqrt Real.pi /
      (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) =
      Real.sqrt (m : ℝ) / (4 * Real.sqrt 2) := by
    rw [hroot]
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    have htwo : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hmSqrt : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hmR)
    field_simp [hpi, htwo, hmSqrt]
    <;> ring
  have hlogdiv : Real.log (2 * Real.pi / (m : ℝ)) =
      Real.log (2 * Real.pi) - Real.log (m : ℝ) := by
    rw [Real.log_div (by positivity) (ne_of_gt hmR)]
  have hlogmul : Real.log (2 * Real.pi * (m : ℝ)) =
      Real.log (2 * Real.pi) + Real.log (m : ℝ) := by
    rw [Real.log_mul (ne_of_gt (show 0 < 2 * Real.pi by positivity))
      (ne_of_gt hmR)]
  have htot :
      ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ)))) /
          Real.sqrt (m : ℝ) =
        (m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) := by
    have hsqrt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) (m : ℝ)]
    rw [hsqrt]
    have hmSqrt : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hmR)
    have htwo : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp [hmSqrt, htwo]
    rw [Real.sq_sqrt hmR.le]
    <;> ring
  have hinside :
      ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
          (2 * Real.sqrt 2 / Real.pi) *
            (Real.sqrt Real.pi /
                (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (1 + Real.log (m : ℝ)) +
              Real.sqrt Real.pi /
                (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (Real.eulerMascheroniConstant + 2 * Real.log 2 +
                  Real.log (2 * Real.pi / (m : ℝ))) +
              Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi))) /
        Real.sqrt (m : ℝ) =
      (m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) +
        (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
            Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi +
        Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
          (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ)) := by
    rw [add_div, htot, hcoeff1, hcoeff2, hlogdiv, hlogmul]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have htwo : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hmSqrt : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hmR)
    field_simp [hpi, htwo, hmSqrt]
    <;> ring
  have hsqrtPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
  have hmul := mul_le_mul_of_nonneg_right hbound
    (inv_nonneg.mpr hsqrtPos.le)
  have hdiv : uniformC0Bound m / Real.sqrt (m : ℝ) ≤
      (Real.exp (Real.pi / (4 * (m : ℝ))) *
        ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
          (2 * Real.sqrt 2 / Real.pi) *
            (Real.sqrt Real.pi /
                (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (1 + Real.log (m : ℝ)) +
              Real.sqrt Real.pi /
                (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
                (Real.eulerMascheroniConstant + 2 * Real.log 2 +
                  Real.log (2 * Real.pi / (m : ℝ))) +
              Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi)))) /
        Real.sqrt (m : ℝ) := by
    simpa [div_eq_mul_inv, mul_assoc] using hmul
  let A : ℝ := (m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
    (2 * Real.sqrt 2 / Real.pi) *
      (Real.sqrt Real.pi /
          (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi /
          (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 +
            Real.log (2 * Real.pi / (m : ℝ))) +
        Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi))
  let R : ℝ := (m.totient : ℝ) / (2 * Real.sqrt 2 * (m : ℝ)) +
    (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
      Real.eulerMascheroniConstant / 2 + Real.log 2) / Real.pi +
    Real.sqrt 2 * Real.exp (-2 * Real.pi * (m : ℝ)) /
      (2 * Real.pi ^ 2 * Real.sqrt (m : ℝ))
  have hA : A / Real.sqrt (m : ℝ) = R := by
    simpa [A, R] using hinside
  calc
    _ ≤ _ := hdiv
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) *
        (A / Real.sqrt (m : ℝ)) := by ring
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) * R := by rw [hA]

/-- The fixed-branch contour satisfies the explicit bound `B_m^star` from
the manuscript. No resonant-point exception is needed for this estimate. -/
theorem contourJ_norm_le_uniformC0Bound (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (δ : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    ‖contourJ m (cotangentKernel m (fun k => χ (k : ZMod m)))
        (δ : ℂ)‖ ≤ uniformC0Bound m := by
  have hcontour := contourJ_norm_le_uniform m M hm χ δ hδ₀ hδ₁
  change ‖contourJ m (cotangentKernel m (fun k => χ (k : ZMod m)))
      (δ : ℂ)‖ ≤
    Real.exp (Real.pi / (4 * (m : ℝ))) *
      ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
        (2 * Real.sqrt 2 / Real.pi) *
          ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2))
  calc
    ‖contourJ m (cotangentKernel m (fun k => χ (k : ZMod m)))
        (δ : ℂ)‖ ≤
      (Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi) *
        (∫ x in Set.Ioi (0 : ℝ),
          gaussianDensity m x * omega m (x / Real.sqrt 2)) := hcontour
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) *
          ((1 / Real.pi) *
            ∫ x in Set.Ioi (0 : ℝ),
              gaussianDensity m x * omega m (x / Real.sqrt 2)) := by ring
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) *
          ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
            (2 * Real.sqrt 2 / Real.pi) *
              ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2)) := by
      rw [integral_gaussian_mul_omega m hm,
        normalized_gaussian_omega_integral m hm]

/-- The midpoint-line contour has the same majorant on the closed branch,
including the two endpoint shifts `s = ±1/2`. This is the estimate needed
for the one-sided values at a change of branch. -/
theorem fixedMidpointContour_norm_le_uniformC0Bound
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ s : ℝ) (hcenter : δ + s = (M : ℝ) + 1 / 2)
    (hs : |s| ≤ 1 / 2) :
    ‖fixedGaussianShiftContour m
        (cotangentKernel m (fun k => χ (k : ZMod m))) (δ : ℂ) s‖ ≤
      uniformC0Bound m := by
  have hcontour := fixed_midpoint_contour_norm_le m M hm χ δ s hcenter hs
  change ‖fixedGaussianShiftContour m
      (cotangentKernel m (fun k => χ (k : ZMod m))) (δ : ℂ) s‖ ≤
    Real.exp (Real.pi / (4 * (m : ℝ))) *
      ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
        (2 * Real.sqrt 2 / Real.pi) *
          ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2))
  calc
    ‖fixedGaussianShiftContour m
        (cotangentKernel m (fun k => χ (k : ZMod m))) (δ : ℂ) s‖ ≤
      (Real.exp (Real.pi / (4 * (m : ℝ))) / Real.pi) *
        (∫ x in Set.Ioi (0 : ℝ),
          gaussianDensity m x * omega m (x / Real.sqrt 2)) := hcontour
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) *
          ((1 / Real.pi) *
            ∫ x in Set.Ioi (0 : ℝ),
              gaussianDensity m x * omega m (x / Real.sqrt 2)) := by ring
    _ = Real.exp (Real.pi / (4 * (m : ℝ))) *
          ((m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
            (2 * Real.sqrt 2 / Real.pi) *
              ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2)) := by
      rw [integral_gaussian_mul_omega m hm,
        normalized_gaussian_omega_integral m hm]

/-- The leading coefficient in Lemma 4.7 obeys the uniform bound on each
fixed branch. The branch inequalities are precisely the condition that its
saddle parameter lies in that branch. -/
theorem leadingC0_norm_le_uniformC0Bound
    (m N M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (p : ℝ)
    (hδ₀ : (M : ℝ) < (N : ℝ) + ((m : ℝ) - p) / 2)
    (hδ₁ : (N : ℝ) + ((m : ℝ) - p) / 2 < (M : ℝ) + 1) :
    ‖leadingC0 m N (cotangentKernel m (fun k => χ (k : ZMod m))) p‖ ≤
      uniformC0Bound m := by
  have hphase : ‖Complex.exp (-Complex.I * (Real.pi : ℂ) / 8)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hδ : saddleDelta m N p =
      (((N : ℝ) + ((m : ℝ) - p) / 2 : ℝ) : ℂ) := by
    unfold saddleDelta
    push_cast
    ring
  rw [leadingC0, norm_mul, hphase, one_mul, hδ]
  exact contourJ_norm_le_uniformC0Bound m M hm χ
    ((N : ℝ) + ((m : ℝ) - p) / 2) hδ₀ hδ₁

end DirichletHeat.C0.UniformC0Contour
