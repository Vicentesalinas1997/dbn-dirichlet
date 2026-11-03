import C0.ContourShiftAlgebra
import C0.CotangentResidue
import Mathlib.Tactic

/-!
# Uniform cotangent bounds on the closing sides

This file isolates estimates needed when the finite parallelogram between
the two saddle contours is closed at parameters `u = ±R`.  Unlike a saddle
line through a nonintegral real point, these sides stay away from the poles
because their imaginary parts are nonzero.  The bound below is uniform in
the real displacement along the side.
-/

set_option autoImplicit false

noncomputable section

open scoped Interval

namespace DirichletHeat.C0.ContourTail

open Filter
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.CotangentResidue

/-- A point on a closing side of the parallelogram, with real displacement
`m θ` from the original saddle crossing. -/
def stripPoint (m : ℕ) (δ u θ : ℝ) : ℂ :=
  ((δ + (m : ℝ) * θ : ℝ) : ℂ) + lineDirection * (u : ℂ)

/-- Exact modulus of the centered Gaussian on a vertical closing side of
the finite parallelogram. -/
theorem saddleGaussian_strip_norm (m : ℕ) (hm : 0 < m)
    (δ θ u : ℝ) :
    ‖saddleGaussian m δ (stripPoint m δ u θ)‖ =
      Real.exp (-(2 * Real.pi / (m : ℝ)) * u ^ 2 -
        4 * Real.pi * θ * lineDirection.im * u) := by
  have hmC : (m : ℂ) = (m : ℝ) := by push_cast; rfl
  have hshift : stripPoint m δ u θ - (δ : ℂ) =
      (m * θ : ℝ) + lineDirection * (u : ℂ) := by
    dsimp [stripPoint]
    push_cast
    ring
  let w : ℂ := (m * θ : ℝ) + lineDirection * (u : ℂ)
  have hwre : w.re = m * θ + lineDirection.re * u := by
    dsimp [w]
    simp [Complex.mul_re]
  have hwim : w.im = lineDirection.im * u := by
    dsimp [w]
    simp [Complex.mul_im]
  have himline : 2 * lineDirection.re * lineDirection.im = 1 := by
    have hsquare := congrArg Complex.im lineDirection_sq
    rw [pow_two, Complex.mul_im, Complex.I_im] at hsquare
    nlinarith [hsquare]
  have hw2im : (w ^ 2).im = 2 * (m * θ) * lineDirection.im * u + u ^ 2 := by
    rw [pow_two, Complex.mul_im, hwre, hwim]
    nlinarith [himline]
  let e : ℂ := (2 * (Real.pi : ℂ) * Complex.I * w ^ 2) / (m : ℂ)
  have hreal : e.re = -(2 * Real.pi / (m : ℝ)) * (w ^ 2).im := by
    dsimp [e]
    rw [hmC, Complex.div_ofReal_re]
    have hnum :
        ((2 * (Real.pi : ℂ) * Complex.I * w ^ 2).re) =
          -2 * Real.pi * (w ^ 2).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnum]
    ring
  have hexponent :
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * w ^ 2 = e := by
    dsimp [e]
    field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hm)]
  rw [saddleGaussian, hshift, hexponent, Complex.norm_exp, hreal]
  rw [hw2im]
  congr 1
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hmR]
  ring

/-- Once the side parameter is at least `4m` from the saddle, the Gaussian
decays at least like `exp(-πu²/m)`, uniformly for `0 ≤ θ ≤ 1`. -/
theorem saddleGaussian_strip_norm_le (m : ℕ) (hm : 0 < m)
    (δ θ u : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : 4 * (m : ℝ) ≤ |u|) :
    ‖saddleGaussian m δ (stripPoint m δ u θ)‖ ≤
      Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  rw [saddleGaussian_strip_norm m hm δ θ u]
  apply Real.exp_le_exp.mpr
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have himle : |lineDirection.im| ≤ 1 := by
    calc
      |lineDirection.im| ≤ ‖lineDirection‖ := Complex.abs_im_le_norm _
      _ = 1 := by
        unfold lineDirection
        rw [Complex.norm_exp]
        simp
  have hlinear :
      -4 * Real.pi * θ * lineDirection.im * u ≤ 4 * Real.pi * |u| := by
    have hθim : |θ * lineDirection.im| ≤ 1 := by
      calc
        |θ * lineDirection.im| = |θ| * |lineDirection.im| := abs_mul _ _
        _ ≤ 1 * 1 := by
          apply mul_le_mul
          · rw [abs_of_nonneg hθ]
            exact hθ1
          · exact himle
          · exact abs_nonneg _
          · norm_num
        _ = 1 := by ring
    have hmul :
        |4 * Real.pi * θ * lineDirection.im * u| ≤ 4 * Real.pi * |u| := by
      calc
        |4 * Real.pi * θ * lineDirection.im * u| =
            (4 * Real.pi) * |θ * lineDirection.im| * |u| := by
              rw [abs_mul, abs_mul, abs_mul,
                abs_of_pos (by positivity : 0 < 4 * Real.pi)]
              rw [abs_mul]
              ring
        _ ≤ 4 * Real.pi * 1 * |u| := by
              gcongr
        _ = 4 * Real.pi * |u| := by ring
    calc
      -4 * Real.pi * θ * lineDirection.im * u ≤
          -(4 * Real.pi * θ * lineDirection.im * u) := by
            ring_nf
            exact le_rfl
      _ ≤ |4 * Real.pi * θ * lineDirection.im * u| := neg_le_abs _
      _ ≤ 4 * Real.pi * |u| := hmul
  have hu_sq : 4 * (m : ℝ) * |u| ≤ u ^ 2 := by
    have habs_nonneg : 0 ≤ |u| := abs_nonneg u
    have hmul := mul_le_mul_of_nonneg_right hu habs_nonneg
    nlinarith [sq_abs u]
  have htail : 4 * Real.pi * |u| ≤ Real.pi / (m : ℝ) * u ^ 2 := by
    calc
      4 * Real.pi * |u| =
          (Real.pi / (m : ℝ)) * (4 * (m : ℝ) * |u|) := by
            field_simp [ne_of_gt hmR]
      _ ≤ (Real.pi / (m : ℝ)) * u ^ 2 := by
            gcongr
  have hcancel :
      -(2 * Real.pi / (m : ℝ)) * u ^ 2 + 4 * Real.pi * |u| ≤
        -(Real.pi / (m : ℝ)) * u ^ 2 := by
    have htwo : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
    rw [htwo]
    linarith
  have hθterm :
      -4 * Real.pi * θ * lineDirection.im * u ≤ 4 * Real.pi * |u| := hlinear
  nlinarith

/-- The same Gaussian decay holds when the real displacement parameter may
have either sign, provided its absolute value is at most one. -/
theorem saddleGaussian_strip_norm_le_abs (m : ℕ) (hm : 0 < m)
    (δ θ u : ℝ) (hθ : |θ| ≤ 1)
    (hu : 4 * (m : ℝ) ≤ |u|) :
    ‖saddleGaussian m δ (stripPoint m δ u θ)‖ ≤
      Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  rw [saddleGaussian_strip_norm m hm δ θ u]
  apply Real.exp_le_exp.mpr
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have himle : |lineDirection.im| ≤ 1 := by
    calc
      |lineDirection.im| ≤ ‖lineDirection‖ := Complex.abs_im_le_norm _
      _ = 1 := by
        unfold lineDirection
        rw [Complex.norm_exp]
        simp
  have htheta_im : |θ * lineDirection.im| ≤ 1 := by
    calc
      |θ * lineDirection.im| = |θ| * |lineDirection.im| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hθ himle (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hlinear :
      -4 * Real.pi * θ * lineDirection.im * u ≤ 4 * Real.pi * |u| := by
    have hmul :
        |4 * Real.pi * θ * lineDirection.im * u| ≤ 4 * Real.pi * |u| := by
      calc
        |4 * Real.pi * θ * lineDirection.im * u| =
            (4 * Real.pi) * |θ * lineDirection.im| * |u| := by
              rw [show 4 * Real.pi * θ * lineDirection.im * u =
                (4 * Real.pi) * (θ * lineDirection.im) * u by ring,
                abs_mul, abs_mul,
                abs_of_pos (by positivity : 0 < 4 * Real.pi)]
        _ ≤ (4 * Real.pi) * 1 * |u| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htheta_im (by positivity)) (abs_nonneg _)
        _ = 4 * Real.pi * |u| := by ring
    calc
      -4 * Real.pi * θ * lineDirection.im * u ≤
          -(4 * Real.pi * θ * lineDirection.im * u) := by ring_nf; exact le_rfl
      _ ≤ |4 * Real.pi * θ * lineDirection.im * u| := neg_le_abs _
      _ ≤ 4 * Real.pi * |u| := hmul
  have hu_sq : 4 * (m : ℝ) * |u| ≤ u ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hu (abs_nonneg u)
    nlinarith [sq_abs u]
  have htail : 4 * Real.pi * |u| ≤ Real.pi / (m : ℝ) * u ^ 2 := by
    calc
      4 * Real.pi * |u| =
          (Real.pi / (m : ℝ)) * (4 * (m : ℝ) * |u|) := by
            field_simp [ne_of_gt hmR]
      _ ≤ Real.pi / (m : ℝ) * u ^ 2 :=
        mul_le_mul_of_nonneg_left hu_sq (by positivity)
  have hcombined :
      -4 * Real.pi * θ * lineDirection.im * u ≤
        Real.pi / (m : ℝ) * u ^ 2 := le_trans hlinear htail
  calc
    -(2 * Real.pi / (m : ℝ)) * u ^ 2 -
        4 * Real.pi * θ * lineDirection.im * u =
        (-(2 * Real.pi / (m : ℝ)) * u ^ 2) +
          (-4 * Real.pi * θ * lineDirection.im * u) := by ring
    _ = (-4 * Real.pi * θ * lineDirection.im * u) +
          (-(2 * Real.pi / (m : ℝ)) * u ^ 2) := by ring
    _ ≤ (Real.pi / (m : ℝ) * u ^ 2) +
          (-(2 * Real.pi / (m : ℝ)) * u ^ 2) := by
      nlinarith [hcombined]
    _ = -(Real.pi / (m : ℝ)) * u ^ 2 := by ring

/-- The exponential variable in each cotangent summand has a modulus that
depends only on the slanted-line parameter, not on the real position along
the closing side. -/
theorem stripExponential_norm (m : ℕ) (_hm : 0 < m) (δ u θ : ℝ) (k : ℕ) :
    ‖saddleExponential m (stripPoint m δ u θ) k‖ =
      Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im) * u) := by
  have hpoint : stripPoint m δ u θ =
      ((δ + (m : ℝ) * θ : ℝ) : ℂ) + lineDirection * (u : ℂ) := rfl
  rw [hpoint, saddleExponential_norm_on_line]
  congr 1
  ring

/-- A cotangent exponential cannot equal one away from the real axis. -/
theorem stripExponential_ne_one (m : ℕ) (hm : 0 < m)
    (δ u θ : ℝ) (k : ℕ) (hu : u ≠ 0) :
    saddleExponential m (stripPoint m δ u θ) k ≠ 1 := by
  intro hq
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hα : 0 < (Real.pi / (m : ℝ)) * lineDirection.im :=
    mul_pos (div_pos Real.pi_pos hmR) lineDirection_im_pos
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hq
  rw [stripExponential_norm m hm δ u θ k] at hnorm
  have hexp : Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im) * u) = 1 := by
    simpa using hnorm
  have hexp' : Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im) * u) =
      Real.exp 0 := by simpa using hexp
  have hz : -((Real.pi / (m : ℝ)) * lineDirection.im) * u = 0 :=
    Real.exp_injective hexp'
  have hcoeff : -((Real.pi / (m : ℝ)) * lineDirection.im) ≠ 0 :=
    ne_of_lt (neg_lt_zero.mpr hα)
  exact hu ((mul_eq_zero.mp hz).resolve_left hcoeff)

/-- On either closing side, the exponential quotient in the cotangent
formula is bounded uniformly once `|u| ≥ 1`. -/
theorem stripExponential_ratio_norm_le
    (m : ℕ) (hm : 0 < m) (δ u θ : ℝ) (k : ℕ)
    (hu : 1 ≤ |u|) :
    ‖(saddleExponential m (stripPoint m δ u θ) k + 1) /
        (1 - saddleExponential m (stripPoint m δ u θ) k)‖ ≤
      (1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
        (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) := by
  let α : ℝ := (Real.pi / (m : ℝ)) * lineDirection.im
  let r : ℝ := Real.exp (-α)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hα : 0 < α := by
    dsimp [α]
    exact mul_pos (div_pos Real.pi_pos hmR) lineDirection_im_pos
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have hqnorm : ‖saddleExponential m (stripPoint m δ u θ) k‖ =
      Real.exp (-α * u) := by
    simpa [α] using stripExponential_norm m hm δ u θ k
  have hu_cases : 1 ≤ u ∨ u ≤ -1 := by
    rcases le_total 0 u with hnonneg | hnonpos
    · left
      simpa [abs_of_nonneg hnonneg] using hu
    · right
      have habs : |u| = -u := abs_of_nonpos hnonpos
      rw [habs] at hu
      linarith
  rcases hu_cases with huR | huL
  · have hqle : ‖saddleExponential m (stripPoint m δ u θ) k‖ ≤ r := by
      rw [hqnorm]
      dsimp [r]
      exact Real.exp_le_exp.mpr (by nlinarith [hα, huR])
    have hquot := exp_cotangent_ratio_norm_le
      (saddleExponential m (stripPoint m δ u θ) k) r hqle hr1
    simpa [r, α] using hquot
  · have hqne : saddleExponential m (stripPoint m δ u θ) k ≠ 0 :=
      Complex.exp_ne_zero _
    have hq1 : saddleExponential m (stripPoint m δ u θ) k ≠ 1 :=
      stripExponential_ne_one m hm δ u θ k (by linarith)
    have hqinvle : ‖(saddleExponential m (stripPoint m δ u θ) k)⁻¹‖ ≤ r := by
      rw [norm_inv, hqnorm]
      have harg : -α * u = -(α * u) := by ring
      rw [harg, Real.exp_neg, inv_inv]
      dsimp [r]
      exact Real.exp_le_exp.mpr (by nlinarith [hα, huL])
    have hinv :
        (saddleExponential m (stripPoint m δ u θ) k + 1) /
            (1 - saddleExponential m (stripPoint m δ u θ) k) =
          -(((saddleExponential m (stripPoint m δ u θ) k)⁻¹ + 1) /
            (1 - (saddleExponential m (stripPoint m δ u θ) k)⁻¹)) := by
      field_simp [hqne, hq1]
      ring
    have hquot := exp_cotangent_ratio_norm_le
        (saddleExponential m (stripPoint m δ u θ) k)⁻¹ r hqinvle hr1
    rw [hinv, norm_neg]
    simpa [r, α] using hquot

/-- The complete finite cotangent kernel has a uniform bound on the two
closing sides for `|u| ≥ 1`; the bound is independent of `δ`, `θ`, and `u`. -/
theorem cotangentKernel_strip_norm_le
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ u θ : ℝ)
    (hu : 1 ≤ |u|) :
    ‖cotangentKernel m χ (stripPoint m δ u θ)‖ ≤
      (Real.pi / (2 * (m : ℝ))) *
        (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ k‖) *
          ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
            (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) : ℝ) := by
  let F := Finset.Icc 1 (2 * m)
  let c : ℝ := Real.pi / (2 * (m : ℝ))
  let B : ℝ := (∑ k ∈ F, ‖χ k‖) *
    ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
      (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) : ℝ)
  have hq : ∀ k ∈ F,
      saddleExponential m (stripPoint m δ u θ) k ≠ 1 := by
    intro k hk
    apply stripExponential_ne_one m hm δ u θ k
    intro hz
    subst u
    norm_num at hu
  have hkernel := cotangentKernel_eq_exponential m hm χ (stripPoint m δ u θ) hq
  have hphase : ∀ k, ‖quadraticPhase m k‖ = 1 :=
    fun k => quadraticPhase_norm_eq_one m k hm
  have hratio : ∀ k ∈ F,
      ‖Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
        (saddleExponential m (stripPoint m δ u θ) k - 1)‖ ≤
        ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
          (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) : ℝ) := by
    intro k hk
    have hden : ‖saddleExponential m (stripPoint m δ u θ) k - 1‖ =
        ‖1 - saddleExponential m (stripPoint m δ u θ) k‖ := by
      rw [show saddleExponential m (stripPoint m δ u θ) k - 1 =
        -(1 - saddleExponential m (stripPoint m δ u θ) k) by ring, norm_neg]
    calc
      _ = ‖saddleExponential m (stripPoint m δ u θ) k + 1‖ /
          ‖saddleExponential m (stripPoint m δ u θ) k - 1‖ := by simp
      _ = ‖saddleExponential m (stripPoint m δ u θ) k + 1‖ /
          ‖1 - saddleExponential m (stripPoint m δ u θ) k‖ := by rw [hden]
      _ = ‖(saddleExponential m (stripPoint m δ u θ) k + 1) /
          (1 - saddleExponential m (stripPoint m δ u θ) k)‖ := by rw [Complex.norm_div]
      _ ≤ _ := stripExponential_ratio_norm_le m hm δ u θ k hu
  have hterm : ∀ k ∈ F,
      ‖χ k * quadraticPhase m k *
        (Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
          (saddleExponential m (stripPoint m δ u θ) k - 1))‖ ≤
      ‖χ k‖ * ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
        (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) : ℝ) := by
    intro k hk
    rw [norm_mul, norm_mul, hphase k]
    calc
      ‖χ k‖ * 1 *
          ‖Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
            (saddleExponential m (stripPoint m δ u θ) k - 1)‖
        = ‖χ k‖ *
          ‖Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
            (saddleExponential m (stripPoint m δ u θ) k - 1)‖ := by ring
      _ ≤ ‖χ k‖ *
          ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
            (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im)))) :=
        mul_le_mul_of_nonneg_left (hratio k hk) (norm_nonneg _)
  have hsum : ‖∑ k ∈ F, χ k * quadraticPhase m k *
      (Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
        (saddleExponential m (stripPoint m δ u θ) k - 1))‖ ≤ B := by
    dsimp [B]
    calc
      _ ≤ ∑ k ∈ F, ‖χ k * quadraticPhase m k *
          (Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
            (saddleExponential m (stripPoint m δ u θ) k - 1))‖ := norm_sum_le F _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        exact hterm k hk
  have hfactor : (Real.pi : ℂ) / (2 * (m : ℂ)) = (c : ℂ) := by
    dsimp [c]
    push_cast
    ring
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hfactorNorm : ‖(Real.pi : ℂ) / (2 * (m : ℂ))‖ = c := by
    rw [hfactor, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [hkernel, exponentialCotangentKernel, Complex.norm_mul, hfactorNorm]
  calc
    c * ‖∑ k ∈ F, χ k * quadraticPhase m k *
        (Complex.I * (saddleExponential m (stripPoint m δ u θ) k + 1) /
          (saddleExponential m (stripPoint m δ u θ) k - 1))‖
      ≤ c * B := mul_le_mul_of_nonneg_left hsum hc
    _ = (Real.pi / (2 * (m : ℝ))) *
        (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ k‖) *
          ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
            (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im)))) := by
      dsimp [B, c, F]
      ring

/-- Explicit bound for the complete cotangent kernel on a closing side. -/
def stripKernelBound (m : ℕ) (χ : ℕ → ℂ) : ℝ :=
  (Real.pi / (2 * (m : ℝ))) *
    (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ k‖) *
      ((1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
        (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))))

/-- The Gaussian-weighted kernel on either closing side is bounded by a
fixed constant times a Gaussian tending to zero. -/
theorem saddleGaussian_mul_cotangentKernel_strip_norm_le
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ θ u : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : 4 * (m : ℝ) ≤ |u|) :
    ‖saddleGaussian m δ (stripPoint m δ u θ) *
        cotangentKernel m χ (stripPoint m δ u θ)‖ ≤
      stripKernelBound m χ * Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  have hmR : 1 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
  have hu1 : 1 ≤ |u| := by
    exact le_trans (by nlinarith) hu
  have hG := saddleGaussian_strip_norm_le m hm δ θ u hθ hθ1 hu
  have hW := cotangentKernel_strip_norm_le m hm χ δ u θ hu1
  have hα : 0 < (Real.pi / (m : ℝ)) * lineDirection.im :=
    mul_pos (div_pos Real.pi_pos (by exact_mod_cast hm)) lineDirection_im_pos
  have hr : Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have hratio : 0 ≤
      (1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
        (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hr.le)
  have hsum : 0 ≤ (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ k‖ : ℝ) := by
    positivity
  have hc : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
  have hB : 0 ≤ stripKernelBound m χ := by
    dsimp [stripKernelBound]
    exact mul_nonneg (mul_nonneg hc hsum) hratio
  calc
    _ = ‖saddleGaussian m δ (stripPoint m δ u θ)‖ *
          ‖cotangentKernel m χ (stripPoint m δ u θ)‖ := norm_mul _ _
    _ ≤ Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) * stripKernelBound m χ :=
      mul_le_mul hG hW (norm_nonneg _) (Real.exp_nonneg _)
    _ = stripKernelBound m χ * Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by ring

/-- The Gaussian-kernel bound on a closing side also holds for a signed
horizontal displacement of absolute size at most one conductor. -/
theorem saddleGaussian_mul_cotangentKernel_strip_norm_le_abs
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ θ u : ℝ)
    (hθ : |θ| ≤ 1) (hu : 4 * (m : ℝ) ≤ |u|) :
    ‖saddleGaussian m δ (stripPoint m δ u θ) *
        cotangentKernel m χ (stripPoint m δ u θ)‖ ≤
      stripKernelBound m χ * Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  have hmR : 1 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
  have hu1 : 1 ≤ |u| := by
    exact le_trans (by nlinarith) hu
  have hG := saddleGaussian_strip_norm_le_abs m hm δ θ u hθ hu
  have hW := cotangentKernel_strip_norm_le m hm χ δ u θ hu1
  have hα : 0 < (Real.pi / (m : ℝ)) * lineDirection.im :=
    mul_pos (div_pos Real.pi_pos (by exact_mod_cast hm)) lineDirection_im_pos
  have hr : Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have hratio : 0 ≤
      (1 + Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) /
        (1 - Real.exp (-((Real.pi / (m : ℝ)) * lineDirection.im))) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hr.le)
  have hsum : 0 ≤ (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ k‖ : ℝ) := by
    positivity
  have hc : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
  have hB : 0 ≤ stripKernelBound m χ := by
    dsimp [stripKernelBound]
    exact mul_nonneg (mul_nonneg hc hsum) hratio
  calc
    _ = ‖saddleGaussian m δ (stripPoint m δ u θ)‖ *
          ‖cotangentKernel m χ (stripPoint m δ u θ)‖ := norm_mul _ _
    _ ≤ Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) * stripKernelBound m χ :=
      mul_le_mul hG hW (norm_nonneg _) (Real.exp_nonneg _)
    _ = stripKernelBound m χ * Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by ring

/-- Integrand for one of the two finite closing sides, including the line
element `dz = m dθ`. -/
def parallelogramSideIntegrand
    (m : ℕ) (χ : ℕ → ℂ) (δ u θ : ℝ) : ℂ :=
  (m : ℂ) * saddleGaussian m δ (stripPoint m δ u θ) *
    cotangentKernel m χ (stripPoint m δ u θ)

/-- Oriented integral along one finite closing side. -/
def parallelogramSideIntegral
    (m : ℕ) (χ : ℕ → ℂ) (δ u : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..1, parallelogramSideIntegrand m χ δ u θ

/-- The integral over either closing side is bounded by an explicit
Gaussian tail. -/
theorem parallelogramSideIntegral_norm_le
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ u : ℝ)
    (hu : 4 * (m : ℝ) ≤ |u|) :
    ‖parallelogramSideIntegral m χ δ u‖ ≤
      (m : ℝ) * stripKernelBound m χ *
        Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  let C : ℝ := (m : ℝ) * stripKernelBound m χ *
    Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2)
  have hbound : ∀ θ ∈ Ι (0 : ℝ) 1,
      ‖parallelogramSideIntegrand m χ δ u θ‖ ≤ C := by
    intro θ hθ
    have hθ' : 0 < θ ∧ θ ≤ 1 := by simpa using hθ
    have hθ0 : 0 ≤ θ := le_of_lt hθ'.1
    have hθ1 : θ ≤ 1 := hθ'.2
    have h := saddleGaussian_mul_cotangentKernel_strip_norm_le
      m hm χ δ θ u hθ0 hθ1 hu
    have h' :
        ‖saddleGaussian m δ (stripPoint m δ u θ)‖ *
          ‖cotangentKernel m χ (stripPoint m δ u θ)‖ ≤
        stripKernelBound m χ * Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
      simpa only [norm_mul] using h
    dsimp [parallelogramSideIntegrand, C]
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc
      (m : ℝ) * ‖saddleGaussian m δ (stripPoint m δ u θ)‖ *
          ‖cotangentKernel m χ (stripPoint m δ u θ)‖
        = (m : ℝ) *
            (‖saddleGaussian m δ (stripPoint m δ u θ)‖ *
              ‖cotangentKernel m χ (stripPoint m δ u θ)‖) := by ring
      _
        ≤ (m : ℝ) * (stripKernelBound m χ *
            Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2)) :=
          mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg m)
      _ = C := by dsimp [C]; ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := parallelogramSideIntegrand m χ δ u) (C := C) hbound
  simpa [parallelogramSideIntegral, C] using hnorm

/-- The Gaussian majorant on a finite closing side tends to zero as its
parameter tends to positive infinity. -/
theorem closingSide_gaussian_tendsto_zero (m : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) :
    Tendsto (fun R : ℝ =>
      (m : ℝ) * stripKernelBound m χ *
        Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) atTop (nhds 0) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcoeff : -(Real.pi / (m : ℝ)) < 0 :=
    neg_lt_zero.mpr (div_pos Real.pi_pos hmR)
  have hpow : Tendsto
      (fun R : ℝ => -(Real.pi / (m : ℝ)) * R ^ 2) atTop atBot :=
    tendsto_neg_const_mul_pow_atTop (by norm_num) hcoeff
  have hexp : Tendsto
      (fun R : ℝ => Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp hpow
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul hexp : Tendsto
      (fun R : ℝ => ((m : ℝ) * stripKernelBound m χ) *
        Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) atTop
      (nhds (((m : ℝ) * stripKernelBound m χ) * 0)))

/-- The integral along the upper finite connector vanishes as the
parallelogram is extended to infinity. -/
theorem parallelogramSideIntegral_tendsto_zero_atTop
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ) :
    Tendsto (fun R : ℝ => parallelogramSideIntegral m χ δ R)
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (4 * (m : ℝ))] with R hR
    have hRnonneg : 0 ≤ R := by
      have hmnonneg : 0 ≤ (m : ℝ) := le_of_lt (by exact_mod_cast hm)
      linarith
    have habs : |R| = R := abs_of_nonneg hRnonneg
    have hbound := parallelogramSideIntegral_norm_le m hm χ δ R
      (by rw [habs]; exact hR)
    have hexp_arg : -(Real.pi / (m : ℝ)) * R ^ 2 =
        -((Real.pi / (m : ℝ)) * R ^ 2) := by ring
    simpa only [habs, hexp_arg] using hbound
  · have h := closingSide_gaussian_tendsto_zero m hm χ
    have harg : ∀ R : ℝ, -(Real.pi / (m : ℝ)) * R ^ 2 =
        -((Real.pi / (m : ℝ)) * R ^ 2) := by intro R; ring
    simpa only [harg] using h

/-- The integral along the lower finite connector also vanishes as the
parallelogram is extended to infinity. -/
theorem parallelogramSideIntegral_tendsto_zero_atBot
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ) :
    Tendsto (fun R : ℝ => parallelogramSideIntegral m χ δ (-R))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (4 * (m : ℝ))] with R hR
    have hRnonneg : 0 ≤ R := by
      have hmnonneg : 0 ≤ (m : ℝ) := le_of_lt (by exact_mod_cast hm)
      linarith
    have habs : |-R| = R := by rw [abs_neg, abs_of_nonneg hRnonneg]
    have hbound := parallelogramSideIntegral_norm_le m hm χ δ (-R)
      (by rw [habs]; exact hR)
    have hexp_arg : -(Real.pi / (m : ℝ)) * R ^ 2 =
        -((Real.pi / (m : ℝ)) * R ^ 2) := by ring
    simpa only [neg_sq, hexp_arg] using hbound
  · have h := closingSide_gaussian_tendsto_zero m hm χ
    have harg : ∀ R : ℝ, -(Real.pi / (m : ℝ)) * R ^ 2 =
        -((Real.pi / (m : ℝ)) * R ^ 2) := by intro R; ring
    simpa only [harg] using h

#print axioms stripExponential_norm
#print axioms stripExponential_ne_one
#print axioms stripExponential_ratio_norm_le
#print axioms cotangentKernel_strip_norm_le
#print axioms saddleGaussian_strip_norm
#print axioms saddleGaussian_strip_norm_le
#print axioms saddleGaussian_mul_cotangentKernel_strip_norm_le
#print axioms parallelogramSideIntegral_norm_le
#print axioms closingSide_gaussian_tendsto_zero
#print axioms parallelogramSideIntegral_tendsto_zero_atTop
#print axioms parallelogramSideIntegral_tendsto_zero_atBot

end DirichletHeat.C0.ContourTail

end
