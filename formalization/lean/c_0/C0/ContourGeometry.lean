import Mathlib.Tactic
import C0.ContourShiftAlgebra

/-!
# Geometry of the finite contour deformation

The parallelogram between the two saddle lines has parameters
`z = δ + exp(iπ/4) u + m θ`, with `u ∈ [-R,R]` and `θ ∈ [0,1]`.
This file identifies every integer point in that region.  If
`M < δ < M+1`, the only such points are the crossed integers
`M+1,...,M+m`, and they lie on the real segment `u=0`.
-/

set_option autoImplicit false

noncomputable section

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra

namespace DirichletHeat.C0.ContourGeometry

/-- A point in the parallelogram between the two saddle contours. -/
def saddleParallelogramPoint (m : ℕ) (δ u θ : ℝ) : ℂ :=
  (δ : ℂ) + lineDirection * (u : ℂ) + (m : ℂ) * (θ : ℂ)

/-- The imaginary coordinate of a point in the saddle parallelogram. -/
theorem saddleParallelogramPoint_im (m : ℕ) (δ u θ : ℝ) :
    (saddleParallelogramPoint m δ u θ).im = lineDirection.im * u := by
  simp [saddleParallelogramPoint, Complex.add_im, Complex.mul_im]

/-- If a point in the parallelogram is an integer, its slanted-line parameter
is zero. Under the nonintegral branch condition `M < δ < M+1`, the integer is
one of exactly the `m` crossed integers. -/
theorem integer_point_in_saddleParallelogram
    (m M n : ℕ) (δ u θ : ℝ)
    (hm : 0 < m) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hz : saddleParallelogramPoint m δ u θ = (n : ℂ)) :
    u = 0 ∧ M + 1 ≤ n ∧ n ≤ M + m := by
  have him : lineDirection.im * u = 0 := by
    have h := congrArg Complex.im hz
    simpa [saddleParallelogramPoint_im] using h
  have hu : u = 0 := (mul_eq_zero.mp him).resolve_left lineDirection_im_pos.ne'
  have hre : δ + (m : ℝ) * θ = (n : ℝ) := by
    have h := congrArg Complex.re hz
    simpa [saddleParallelogramPoint, Complex.add_re, Complex.mul_re, hu] using h
  have hnloR : (M : ℝ) + 1 ≤ (n : ℝ) := by
    have hn_gt : (M : ℝ) < (n : ℝ) := by
      rw [← hre]
      have hmθ : 0 ≤ (m : ℝ) * θ := mul_nonneg (by positivity) hθ₀
      linarith
    exact_mod_cast (show M + 1 ≤ n by exact_mod_cast hn_gt)
  have hnhiR : (n : ℝ) < (M : ℝ) + (m : ℝ) + 1 := by
    rw [← hre]
    have hmθ : (m : ℝ) * θ ≤ (m : ℝ) := by
      exact mul_le_of_le_one_right (by positivity) hθ₁
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hnlo : M + 1 ≤ n := by exact_mod_cast hnloR
  have hnhi : n ≤ M + m := by
    have hcast : (n : ℝ) < (M + m + 1 : ℕ) := by exact_mod_cast hnhiR
    have hnat : n < M + m + 1 := by exact_mod_cast hcast
    omega
  exact ⟨hu, hnlo, hnhi⟩

/-- The same classification for an arbitrary integer cast. Since the saddle
crossing lies to the right of `M ≥ 0`, every integer point in the strip is
positive and can be represented by a natural number. -/
theorem int_point_in_saddleParallelogram
    (m M : ℕ) (q : ℤ) (δ u θ : ℝ)
    (hm : 0 < m) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hz : saddleParallelogramPoint m δ u θ = (q : ℂ)) :
    u = 0 ∧ 0 ≤ q ∧ M + 1 ≤ q.toNat ∧ q.toNat ≤ M + m := by
  have him : lineDirection.im * u = 0 := by
    have h := congrArg Complex.im hz
    simpa [saddleParallelogramPoint_im] using h
  have hu : u = 0 :=
    (mul_eq_zero.mp him).resolve_left lineDirection_im_pos.ne'
  have hre : δ + (m : ℝ) * θ = (q : ℝ) := by
    have h := congrArg Complex.re hz
    simpa [saddleParallelogramPoint, Complex.add_re, Complex.mul_re, hu] using h
  have hqR : 0 < (q : ℝ) := by
    rw [← hre]
    have hmθ : 0 ≤ (m : ℝ) * θ := mul_nonneg (by positivity) hθ₀
    linarith
  have hq0 : 0 ≤ q := by exact_mod_cast (le_of_lt hqR)
  have hqeq : q = (q.toNat : ℤ) := (Int.toNat_of_nonneg hq0).symm
  have hqC : (q : ℂ) = (q.toNat : ℂ) := by exact_mod_cast hqeq
  have hzNat : saddleParallelogramPoint m δ u θ = (q.toNat : ℂ) := by
    rw [← hqC]
    exact hz
  obtain ⟨_, hlo, hhi⟩ := integer_point_in_saddleParallelogram
    m M q.toNat δ u θ hm hδ₀ hδ₁ hθ₀ hθ₁ hzNat
  exact ⟨hu, hq0, hlo, hhi⟩

/-- No point on the four finite boundary edges is an integer when the two
crossings `δ` and `δ+m` are nonintegral and the slanted edges are truncated at
nonzero parameters `±R`. -/
theorem no_integer_on_saddleParallelogram_boundary
    (m : ℕ) (M n : ℕ) (δ R : ℝ)
    (hm : 0 < m) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hR : 0 < R) {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hside : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    saddleParallelogramPoint m δ u θ ≠ (n : ℂ) := by
  intro hz
  obtain ⟨hu, _, _⟩ := integer_point_in_saddleParallelogram
    m M n δ u θ hm hδ₀ hδ₁ hθ₀ hθ₁ hz
  rcases hside with huL | huR | hθ0 | hθ1
  · rw [hu] at huL
    linarith
  · rw [hu] at huR
    linarith
  · subst θ
    have hre : δ = (n : ℝ) := by
      have h := congrArg Complex.re hz
      simpa [saddleParallelogramPoint, Complex.add_re, Complex.mul_re, hu] using h
    have hn_gt : (M : ℝ) < (n : ℝ) := by linarith
    have hn_lt : (n : ℝ) < (M : ℝ) + 1 := by linarith
    have hn_nat : M < n := by exact_mod_cast hn_gt
    have hn_nat' : n < M + 1 := by exact_mod_cast hn_lt
    omega
  · subst θ
    have hre : δ + (m : ℝ) = (n : ℝ) := by
      have h := congrArg Complex.re hz
      simpa [saddleParallelogramPoint, Complex.add_re, Complex.mul_re, hu] using h
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn_gt : (M : ℝ) + (m : ℝ) < (n : ℝ) := by linarith
    have hn_lt : (n : ℝ) < (M : ℝ) + (m : ℝ) + 1 := by linarith
    have hn_nat : M + m < n := by exact_mod_cast hn_gt
    have hn_nat' : n < M + m + 1 := by exact_mod_cast hn_lt
    omega

/-- No integer pole of the cotangent kernel lies on the finite boundary of
the parallelogram. This includes negative integers; the parallelogram lies to
the right of `M ≥ 0`, so any integer point it contains is positive. -/
theorem no_int_on_saddleParallelogram_boundary
    (m : ℕ) (M : ℕ) (q : ℤ) (δ R : ℝ)
    (hm : 0 < m) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hR : 0 < R) {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hside : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    saddleParallelogramPoint m δ u θ ≠ (q : ℂ) := by
  intro hz
  obtain ⟨_, hq0, _, _⟩ := int_point_in_saddleParallelogram
    m M q δ u θ hm hδ₀ hδ₁ hθ₀ hθ₁ hz
  have hqeq : q = (q.toNat : ℤ) := (Int.toNat_of_nonneg hq0).symm
  have hqC : (q : ℂ) = (q.toNat : ℂ) := by exact_mod_cast hqeq
  have hzNat : saddleParallelogramPoint m δ u θ = (q.toNat : ℂ) := by
    rw [← hqC]
    exact hz
  exact no_integer_on_saddleParallelogram_boundary m M q.toNat δ R
    hm hδ₀ hδ₁ hR hθ₀ hθ₁ hside hzNat

#print axioms integer_point_in_saddleParallelogram
#print axioms int_point_in_saddleParallelogram
#print axioms no_int_on_saddleParallelogram_boundary

end DirichletHeat.C0.ContourGeometry

end
