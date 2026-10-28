import C0.ParallelogramGreen
import C0.Prop48Remark42
import C0.ContourTail
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

/-!
# Cauchy's theorem between saddle lines at arbitrary real separation

The conductor-width parallelogram used for the residue calculation is a
special case of this lemma.  Here the horizontal separation is an arbitrary
real number, which allows a contour to be fixed at the midpoint of one
integer strip while the Gaussian saddle moves within that strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open scoped Interval

namespace DirichletHeat.C0.VariableWidthCauchy

open DirichletHeat.C0.ParallelogramGreen
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourTail
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.FiniteFourier

/-- Parameterization of the parallelogram joining two saddle lines whose
real crossings differ by `h`. -/
def vMap (h : ℝ) (δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  (δ : ℂ) + lineDirection * (x.1 : ℂ) + (h : ℂ) * (x.2 : ℂ)

/-- Real derivative of `vMap`. -/
def vMapD (h : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight lineDirection +
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight (h : ℂ)

/-- Horizontal component of the pulled-back boundary form. -/
def vF (h : ℝ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (h : ℂ) * F (vMap h δ x)

/-- Vertical component of the pulled-back boundary form. -/
def vG (h : ℝ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -lineDirection * F (vMap h δ x)

theorem vMap_hasF (h δ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (vMap h δ) (vMapD h) x := by
  have h' := (vMapD h).hasFDerivAt (x := x)
  have h'' := h'.const_add (δ : ℂ)
  convert h'' using 1 <;>
    ext y <;>
    simp [vMap, vMapD, ContinuousLinearMap.smulRight_apply] <;>
    ring

theorem vF_hasF (h δ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (x : ℝ × ℝ) :
    HasFDerivAt (vF h δ F)
      ((h : ℂ) • ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (vMap h δ y))
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h) x := by
    have hF' := (hF (vMap h δ x)).hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (vMap_hasF h δ x)
  have hmul := hcomp.const_smul (h : ℂ)
  convert hmul using 1 <;> rfl

theorem vF_hasF_of_at (h δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ)
    (hF : DifferentiableAt ℂ F (vMap h δ x)) :
    HasFDerivAt (vF h δ F)
      ((h : ℂ) • ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (vMap h δ y))
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h) x := by
    have hF' := hF.hasFDerivAt.restrictScalars (𝕜 := ℝ)
    exact HasFDerivAt.comp x hF' (vMap_hasF h δ x)
  have hmul := hcomp.const_smul (h : ℂ)
  convert hmul using 1 <;> rfl

theorem vG_hasF (h δ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (x : ℝ × ℝ) :
    HasFDerivAt (vG h δ F)
      ((-lineDirection) • ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (vMap h δ y))
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h) x := by
    have hF' := (hF (vMap h δ x)).hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (vMap_hasF h δ x)
  have hmul := hcomp.const_smul (-lineDirection)
  convert hmul using 1 <;> rfl

theorem vG_hasF_of_at (h δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ)
    (hF : DifferentiableAt ℂ F (vMap h δ x)) :
    HasFDerivAt (vG h δ F)
      ((-lineDirection) • ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (vMap h δ y))
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h) x := by
    have hF' := hF.hasFDerivAt.restrictScalars (𝕜 := ℝ)
    exact HasFDerivAt.comp x hF' (vMap_hasF h δ x)
  have hmul := hcomp.const_smul (-lineDirection)
  convert hmul using 1 <;> rfl

def vFderiv (h δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℂ := (h : ℂ) •
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)

def vGderiv (h δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℂ := (-lineDirection) •
      ((fderiv ℂ F (vMap h δ x)).restrictScalars ℝ ∘L vMapD h)

theorem pulledBack_divergence_zero (h δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) :
    vFderiv h δ F x (1, 0) + vGderiv h δ F x (0, 1) = 0 := by
  simp [vFderiv, vGderiv, vMap, vMapD, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply]
  ring

/-- The oriented boundary integral of a holomorphic function over the finite
parallelogram between any two parallel saddle lines is zero. The separation
may have either sign and need not be an integer. -/
theorem localParallelogramBoundary_eq_zero
    (h δ R : ℝ) (F : ℂ → ℂ)
    (hF : ∀ x ∈ Set.Icc (min (-R) R) (max (-R) R) ×ˢ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℂ F (vMap h δ x)) :
    ((∫ u : ℝ in -R..R, vG h δ F (u, 1)) -
        ∫ u : ℝ in -R..R, vG h δ F (u, 0)) +
      (∫ θ : ℝ in 0..1, vF h δ F (R, θ)) -
        ∫ θ : ℝ in 0..1, vF h δ F (-R, θ) = 0 := by
  let S : Set (ℝ × ℝ) :=
    Set.Icc (min (-R) R) (max (-R) R) ×ˢ Set.Icc (0 : ℝ) 1
  have hvF : DifferentiableOn ℝ (vF h δ F) S := by
    intro x hx
    have hcomp := (hF x hx).restrictScalars ℝ
    have hcomp' : DifferentiableAt ℝ (fun y : ℝ × ℝ => F (vMap h δ y)) x :=
      hcomp.comp x (vMap_hasF h δ x).differentiableAt
    change DifferentiableWithinAt ℝ
      (fun y : ℝ × ℝ => (h : ℂ) • F (vMap h δ y)) S x
    exact (hcomp'.const_smul (h : ℂ)).differentiableWithinAt
  have hvG : DifferentiableOn ℝ (vG h δ F) S := by
    intro x hx
    have hcomp := (hF x hx).restrictScalars ℝ
    have hcomp' : DifferentiableAt ℝ (fun y : ℝ × ℝ => F (vMap h δ y)) x :=
      hcomp.comp x (vMap_hasF h δ x).differentiableAt
    change DifferentiableWithinAt ℝ
      (fun y : ℝ × ℝ => (-lineDirection) • F (vMap h δ y)) S x
    exact (hcomp'.const_smul (-lineDirection)).differentiableWithinAt
  have hgreen := rectangle_boundary_integral_eq_zero
      (vF h δ F) (vG h δ F) (vFderiv h δ F) (vGderiv h δ F)
      (-R) R 0 1
      (hvF.continuousOn.mono (by
        intro x hx
        simpa [S, Set.uIcc] using hx))
      (hvG.continuousOn.mono (by
        intro x hx
        simpa [S, Set.uIcc] using hx))
      (fun x hx => by
        rcases hx with ⟨hx₁, hx₂⟩
        have hxS : x ∈ S := ⟨Set.Ioo_subset_Icc_self hx₁,
          by simpa using Set.Ioo_subset_Icc_self hx₂⟩
        exact vF_hasF_of_at h δ F x (hF x hxS))
      (fun x hx => by
        rcases hx with ⟨hx₁, hx₂⟩
        have hxS : x ∈ S := ⟨Set.Ioo_subset_Icc_self hx₁,
          by simpa using Set.Ioo_subset_Icc_self hx₂⟩
        exact vG_hasF_of_at h δ F x (hF x hxS))
      (fun x hx => by
        simpa [vFderiv, vGderiv] using pulledBack_divergence_zero h δ F x)
  simpa using hgreen

/-- The oriented integral on a closing side when the two saddle crossings
are separated by an arbitrary real width `h`. -/
def variableSideIntegrand (m : ℕ) (χ : ℕ → ℂ) (δ h u θ : ℝ) : ℂ :=
  (h : ℂ) * saddleGaussian m δ (vMap h δ (u, θ)) *
    cotangentKernel m χ (vMap h δ (u, θ))

def variableSideIntegral (m : ℕ) (χ : ℕ → ℂ) (δ h u : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..1, variableSideIntegrand m χ δ h u θ

/-- The two real crossings may be shifted by any distance at most one half.
The connector integrals still tend to zero, including for negative width. -/
theorem variableSideIntegral_tendsto_zero
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ h : ℝ)
    (hh : |h| ≤ 1 / 2) :
    Tendsto (fun R : ℝ => variableSideIntegral m χ δ h R)
      atTop (nhds 0) := by
  let q : ℝ := Real.pi / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 < q := by dsimp [q]; positivity
  have hmajor : Tendsto (fun R : ℝ => |h| * stripKernelBound m χ *
      Real.exp (-q * R ^ 2)) atTop (nhds 0) := by
    have hpow : Tendsto (fun R : ℝ => -q * R ^ 2) atTop atBot :=
      tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_lt_zero.mpr hq)
    have hexp := Real.tendsto_exp_atBot.comp hpow
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hexp : Tendsto
        (fun R : ℝ => (|h| * stripKernelBound m χ) *
          Real.exp (-q * R ^ 2)) atTop
        (nhds ((|h| * stripKernelBound m χ) * 0)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (4 * (m : ℝ))] with R hR
    have hRnonneg : 0 ≤ R := le_trans (by positivity : 0 ≤ 4 * (m : ℝ)) hR
    have hu : 4 * (m : ℝ) ≤ |R| := by rw [abs_of_nonneg hRnonneg]; exact hR
    have hbound : ‖variableSideIntegral m χ δ h R‖ ≤
        |h| * stripKernelBound m χ * Real.exp (-q * R ^ 2) := by
      let C := |h| * stripKernelBound m χ * Real.exp (-q * R ^ 2)
      have hpoint : ∀ θ ∈ Ι (0 : ℝ) 1,
          ‖variableSideIntegrand m χ δ h R θ‖ ≤ C := by
        intro θ hθ
        have hθ' : 0 < θ ∧ θ ≤ 1 := by simpa using hθ
        have hmle : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
        have htheta : |h * θ / (m : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hmR]
          have hmul : |h * θ| = |h| * |θ| := abs_mul _ _
          rw [hmul, abs_of_pos hθ'.1]
          have hprod : |h| * θ ≤ (1 / 2) * 1 :=
            mul_le_mul hh hθ'.2 (le_of_lt hθ'.1) (by norm_num)
          have hdenom : (0 : ℝ) < (m : ℝ) := hmR
          rw [div_le_one hdenom]
          nlinarith [hmle, hprod]
        have hmap : vMap h δ (R, θ) =
            stripPoint m δ R (h * θ / (m : ℝ)) := by
          have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
          dsimp [vMap, stripPoint]
          push_cast
          field_simp [hmC]
          ring_nf
        have hkernel := saddleGaussian_mul_cotangentKernel_strip_norm_le_abs
          m hm χ δ (h * θ / (m : ℝ)) R htheta hu
        dsimp [variableSideIntegrand, C]
        rw [hmap]
        calc
          ‖(h : ℂ) * saddleGaussian m δ
              (stripPoint m δ R (h * θ / (m : ℝ))) *
              cotangentKernel m χ (stripPoint m δ R (h * θ / (m : ℝ)))‖
              = |h| * ‖saddleGaussian m δ
                  (stripPoint m δ R (h * θ / (m : ℝ))) *
                  cotangentKernel m χ (stripPoint m δ R (h * θ / (m : ℝ)))‖ := by
                    simp [norm_mul, mul_assoc]
          _ ≤ |h| * (stripKernelBound m χ *
                Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) :=
              mul_le_mul_of_nonneg_left hkernel (abs_nonneg h)
          _ = C := by dsimp [C, q]; ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := variableSideIntegrand m χ δ h R) (C := C) hpoint
      simpa [variableSideIntegral, C] using hnorm
    have hqarg : -q * R ^ 2 = -(Real.pi / (m : ℝ) * R ^ 2) := by dsimp [q]; ring
    simpa only [hqarg] using hbound
  · have harg : ∀ R : ℝ, -q * R ^ 2 = -(Real.pi / (m : ℝ) * R ^ 2) := by
      intro R
      dsimp [q]
      ring
    simpa only [harg] using hmajor

/-- The same connector estimate as the horizontal parameter tends to
negative infinity. -/
theorem variableSideIntegral_tendsto_zero_neg
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ h : ℝ)
    (hh : |h| ≤ 1 / 2) :
    Tendsto (fun R : ℝ => variableSideIntegral m χ δ h (-R))
      atTop (nhds 0) := by
  let q : ℝ := Real.pi / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 < q := by dsimp [q]; positivity
  have hmajor : Tendsto (fun R : ℝ => |h| * stripKernelBound m χ *
      Real.exp (-q * R ^ 2)) atTop (nhds 0) := by
    have hpow : Tendsto (fun R : ℝ => -q * R ^ 2) atTop atBot :=
      tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_lt_zero.mpr hq)
    have hexp := Real.tendsto_exp_atBot.comp hpow
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hexp : Tendsto
        (fun R : ℝ => (|h| * stripKernelBound m χ) *
          Real.exp (-q * R ^ 2)) atTop
        (nhds ((|h| * stripKernelBound m χ) * 0)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (4 * (m : ℝ))] with R hR
    have hRnonneg : 0 ≤ R := le_trans (by positivity : 0 ≤ 4 * (m : ℝ)) hR
    have hu : 4 * (m : ℝ) ≤ |-R| := by rw [abs_neg, abs_of_nonneg hRnonneg]; exact hR
    have hbound : ‖variableSideIntegral m χ δ h (-R)‖ ≤
        |h| * stripKernelBound m χ * Real.exp (-q * R ^ 2) := by
      let C := |h| * stripKernelBound m χ * Real.exp (-q * R ^ 2)
      have hpoint : ∀ θ ∈ Ι (0 : ℝ) 1,
          ‖variableSideIntegrand m χ δ h (-R) θ‖ ≤ C := by
        intro θ hθ
        have hθ' : 0 < θ ∧ θ ≤ 1 := by simpa using hθ
        have hmle : 1 ≤ (m : ℝ) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
        have htheta : |h * θ / (m : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hmR]
          rw [abs_mul, abs_of_pos hθ'.1]
          have hprod : |h| * θ ≤ (1 / 2) * 1 :=
            mul_le_mul hh hθ'.2 (le_of_lt hθ'.1) (by norm_num)
          rw [div_le_one hmR]
          nlinarith [hmle, hprod]
        have hmap : vMap h δ (-R, θ) =
            stripPoint m δ (-R) (h * θ / (m : ℝ)) := by
          have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
          dsimp [vMap, stripPoint]
          push_cast
          field_simp [hmC]
          ring_nf
        have hkernel := saddleGaussian_mul_cotangentKernel_strip_norm_le_abs
          m hm χ δ (h * θ / (m : ℝ)) (-R) htheta hu
        dsimp [variableSideIntegrand, C]
        rw [hmap]
        calc
          ‖(h : ℂ) * saddleGaussian m δ
              (stripPoint m δ (-R) (h * θ / (m : ℝ))) *
              cotangentKernel m χ (stripPoint m δ (-R) (h * θ / (m : ℝ)))‖
              = |h| * ‖saddleGaussian m δ
                  (stripPoint m δ (-R) (h * θ / (m : ℝ))) *
                  cotangentKernel m χ (stripPoint m δ (-R) (h * θ / (m : ℝ)))‖ := by
                    simp [norm_mul, mul_assoc]
          _ ≤ |h| * (stripKernelBound m χ *
                Real.exp (-(Real.pi / (m : ℝ)) * (-R) ^ 2)) :=
              mul_le_mul_of_nonneg_left hkernel (abs_nonneg h)
          _ = C := by dsimp [C, q]; ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := variableSideIntegrand m χ δ h (-R)) (C := C) hpoint
      simpa [variableSideIntegral, C] using hnorm
    have hqarg : -q * R ^ 2 = -(Real.pi / (m : ℝ) * (-R) ^ 2) := by
      dsimp [q]
      ring
    simpa only [hqarg] using hbound
  · have harg : ∀ R : ℝ,
      -q * R ^ 2 = -(Real.pi / (m : ℝ) * (-R) ^ 2) := by
      intro R
      dsimp [q]
      ring
    simpa only [harg] using hmajor

end DirichletHeat.C0.VariableWidthCauchy

end
