import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic

/-!
# Finite Fourier identity for the leading coefficient

This module proves the finite endpoint-weight identity used in the proof
of Proposition 4.8. It is the algebraic identity

  (z^n - 1)(z + 1) = 2(z - 1) \sum_{r=0}^n beta_{n,r} z^r,

where the two endpoint weights are one half and all interior weights are
one. It also proves the finite Fourier identity for the concrete cotangent
kernel, including the Gauss-type sums and an explicit exclusion of poles.
Contour deformation and Gaussian integration are not part of this file.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.FiniteFourier

/-- Endpoint weights in the finite polynomial identity. -/
def beta (n r : ℕ) : ℂ := if r = 0 ∨ r = n then (1 / 2 : ℂ) else 1

/-- The polynomial with half weights at both endpoints. -/
def weightedPolynomial (n : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), beta n r * z ^ r

/-- Exponential variable used to express the cotangent kernel as a finite
Fourier polynomial. -/
def saddleExponential (m : ℕ) (x : ℂ) (k : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ))

/-- The quadratic phase in the finite character sums. -/
def quadraticPhase (m k : ℕ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ))

/-- The Gauss-type sum from the manuscript; the index `k` runs from 1 to
`2m`, inclusive. -/
def gaussSum (m : ℕ) (χ : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (2 * m),
    χ k * Complex.exp (-(Real.pi : ℂ) * Complex.I *
      ((k : ℂ) ^ 2 + (r : ℂ) * (k : ℂ)) / (m : ℂ))

/-- The same coefficient before factoring out the `x`-dependent phase. -/
def gaussCoefficient (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (2 * m),
    χ k * quadraticPhase m k * (saddleExponential m x k) ^ r

/-- Finite Fourier sum after the polynomial identity, before evaluating the
Gaussian contour integral. -/
def weightedGaussFourier (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (4 * m + 1),
    beta (4 * m) r * gaussCoefficient m χ x r

/-- The cotangent kernel from the manuscript. -/
def cotangentKernel (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) : ℂ :=
  ((Real.pi : ℂ) / (2 * (m : ℂ))) *
    ∑ k ∈ Finset.Icc 1 (2 * m),
      χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          ((x - (k : ℂ)) / (2 * (m : ℂ))))

/-- The same kernel after writing cotangent as an exponential quotient. -/
def exponentialCotangentKernel (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) : ℂ :=
  ((Real.pi : ℂ) / (2 * (m : ℂ))) *
    ∑ k ∈ Finset.Icc 1 (2 * m),
      χ k * quadraticPhase m k *
        (Complex.I * (saddleExponential m x k + 1) /
          (saddleExponential m x k - 1))

/-- The exponential variable has the fourth-conductor periodicity needed
for the finite Fourier identity. -/
theorem saddleExponential_period (m : ℕ) (hm : 0 < m) (x : ℂ) (k : ℕ) :
    (saddleExponential m x k) ^ (4 * m) =
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg :
      ((4 * m : ℕ) : ℂ) *
          ((Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ)) =
        4 * (Real.pi : ℂ) * Complex.I * x -
          ((2 * k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hmC]
    ring
  have hperiod : Complex.exp
      (((2 * k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I (2 * k)
  unfold saddleExponential
  rw [← Complex.exp_nat_mul, harg, Complex.exp_sub, hperiod]
  simp

/-- Away from the poles, the cotangent in the kernel equals its exponential
quotient. -/
theorem cotangent_eq_exponential_ratio
    (m : ℕ) (hm : 0 < m) (x : ℂ) (k : ℕ)
    (hz : saddleExponential m x k ≠ 1) :
    Complex.cot ((Real.pi : ℂ) *
      ((x - (k : ℂ)) / (2 * (m : ℂ)))) =
        Complex.I * (saddleExponential m x k + 1) /
          (saddleExponential m x k - 1) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((x - (k : ℂ)) / (2 * (m : ℂ)))) = saddleExponential m x k := by
    unfold saddleExponential
    congr 1
    field_simp [hmC]
  rw [Complex.cot_pi_eq_exp_ratio, hexp]
  field_simp [hz, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- On a line that avoids the poles, the concrete cotangent kernel agrees
with its exponential-quotient form. -/
theorem cotangentKernel_eq_exponential
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (x : ℂ)
    (hz : ∀ k ∈ Finset.Icc 1 (2 * m), saddleExponential m x k ≠ 1) :
    cotangentKernel m χ x = exponentialCotangentKernel m χ x := by
  unfold cotangentKernel exponentialCotangentKernel
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [cotangent_eq_exponential_ratio m hm x k (hz k hk)]

/-- Factoring the `x`-phase from a Gauss coefficient gives precisely the
Gauss sum used in the manuscript. -/
theorem gaussCoefficient_eq_phase_mul_gaussSum
    (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) (r : ℕ) :
    gaussCoefficient m χ x r =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) *
        gaussSum m χ r := by
  unfold gaussCoefficient gaussSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hphase :
      (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) +
        ((Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ)) * r =
      ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) +
        (-(Real.pi : ℂ) * Complex.I *
          ((k : ℂ) ^ 2 + (r : ℂ) * (k : ℂ)) / (m : ℂ)) := by
    ring
  have hphase' := hphase
  rw [mul_comm ((Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ))
    (r : ℂ)] at hphase'
  rw [saddleExponential, quadraticPhase, ← Complex.exp_nat_mul]
  calc
    χ k * Complex.exp (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) *
        Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I *
          (x - (k : ℂ)) / (m : ℂ))) =
      χ k * (Complex.exp (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) *
        Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I *
          (x - (k : ℂ)) / (m : ℂ)))) := by ring
    _ = χ k * Complex.exp (
        (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) +
          (r : ℂ) * ((Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ))) := by
        rw [← Complex.exp_add]
    _ = χ k * (Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I *
          ((k : ℂ) ^ 2 + (r : ℂ) * (k : ℂ)) / (m : ℂ))) := by
        rw [hphase', Complex.exp_add]
    _ = Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) *
        (χ k * Complex.exp (-(Real.pi : ℂ) * Complex.I *
          ((k : ℂ) ^ 2 + (r : ℂ) * (k : ℂ)) / (m : ℂ))) := by ring

/-- A finite-sum interchange used to pass from the polynomial identity to
the coefficient sums. -/
theorem weightedPolynomial_sum_swap {α : Type*} (s : Finset α)
    (a z : α → ℂ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), beta n r *
      (∑ k ∈ s, a k * z k ^ r)) =
      ∑ k ∈ s, a k * weightedPolynomial n (z k) := by
  unfold weightedPolynomial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro r hr
  ring

private theorem beta_eq_on_prefix {n r : ℕ} (hr : r < n) :
    beta (n + 1) r = beta n r := by
  by_cases hr0 : r = 0
  · subst r
    simp [beta, Nat.ne_of_gt hr]
  · have hrn : r ≠ n := Nat.ne_of_lt hr
    have hrnext : r ≠ n + 1 := by omega
    simp [beta, hr0, hrn, hrnext]

/-- Increasing the degree moves the old right endpoint from weight `1/2`
to weight `1`, and adds the new endpoint with weight `1/2`. -/
private theorem weightedPolynomial_succ (n : ℕ) (hn : 0 < n) (z : ℂ) :
    weightedPolynomial (n + 1) z =
      weightedPolynomial n z + (1 / 2 : ℂ) * z ^ n +
        (1 / 2 : ℂ) * z ^ (n + 1) := by
  unfold weightedPolynomial
  simp only [Finset.sum_range_succ]
  have hcommon :
      (∑ r ∈ Finset.range n, beta (n + 1) r * z ^ r) =
        ∑ r ∈ Finset.range n, beta n r * z ^ r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [beta_eq_on_prefix (Finset.mem_range.mp hr)]
  rw [hcommon]
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [beta, hn0]
  ring

/-- The endpoint-weighted geometric polynomial identity used in the
Fourier expansion of the cotangent kernel. -/
theorem weightedPolynomial_identity (n : ℕ) (hn : 0 < n) (z : ℂ) :
    (z ^ n - 1) * (z + 1) =
      2 * (z - 1) * weightedPolynomial n z := by
  induction n using Nat.case_strong_induction_on with
  | hz => omega
  | hi n ih =>
      by_cases hn1 : n = 0
      · subst n
        norm_num [weightedPolynomial, beta, Finset.sum_range_succ]; ring
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn1
        have hprev := ih n (by omega) hnpos
        have hnext := weightedPolynomial_succ n hnpos z
        rw [hnext]
        calc
          (z ^ (n + 1) - 1) * (z + 1) =
              (z ^ n - 1) * (z + 1) + (z - 1) * z ^ n * (z + 1) := by ring
          _ = 2 * (z - 1) *
              (weightedPolynomial n z + (1 / 2 : ℂ) * z ^ n +
                (1 / 2 : ℂ) * z ^ (n + 1)) := by rw [hprev]; ring

/-- Multiplying the exponential quotient for the complete kernel by its
Gaussian phase produces the endpoint-weighted polynomial. This is the
finite algebraic step before collecting the character sums by frequency. -/
theorem exponentialKernel_weightedPolynomial
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (x : ℂ)
    (hz : ∀ k ∈ Finset.Icc 1 (2 * m), saddleExponential m x k ≠ 1) :
    (Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
        cotangentKernel m χ x / (2 * (Real.pi : ℂ) * Complex.I) =
      (1 / (2 * (m : ℂ))) *
        (∑ k ∈ Finset.Icc 1 (2 * m),
          χ k * quadraticPhase m k *
            weightedPolynomial (4 * m) (saddleExponential m x k)) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hpiC : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold cotangentKernel
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  let z := saddleExponential m x k
  have hz1 : z ≠ 1 := hz k hk
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hperiod := saddleExponential_period m hm x k
  have hpoly := weightedPolynomial_identity (4 * m) (by omega) z
  have hmain :
      (Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
          (Complex.I * (z + 1) / (z - 1)) =
        2 * Complex.I * weightedPolynomial (4 * m) z := by
    rw [← hperiod]
    calc
      (z ^ (4 * m) - 1) * (Complex.I * (z + 1) / (z - 1)) =
          Complex.I * ((z ^ (4 * m) - 1) * (z + 1) / (z - 1)) := by
            field_simp [hzsub]
      _ = Complex.I * (2 * (z - 1) * weightedPolynomial (4 * m) z / (z - 1)) := by
            rw [hpoly]
      _ = 2 * Complex.I * weightedPolynomial (4 * m) z := by
            field_simp [hzsub]
  rw [cotangent_eq_exponential_ratio m hm x k hz1]
  calc
    (Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
        ((Real.pi : ℂ) / (2 * (m : ℂ)) *
          (χ k * quadraticPhase m k *
            (Complex.I * (z + 1) / (z - 1)))) /
        (2 * (Real.pi : ℂ) * Complex.I) =
      ((Real.pi : ℂ) / (2 * (m : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I)) *
        (χ k * quadraticPhase m k) *
        ((Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
          (Complex.I * (z + 1) / (z - 1)) ) := by ring
    _ = (1 / (2 * (m : ℂ))) *
        (χ k * quadraticPhase m k * weightedPolynomial (4 * m) z) := by
          rw [hmain]
          field_simp [hmC, hpiC, Complex.I_ne_zero]

/-- Reordering the finite polynomial sum collects each frequency into the
Gauss-type coefficient defined in the manuscript. -/
theorem weightedGaussFourier_eq_polynomial_sum
    (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) :
    weightedGaussFourier m χ x =
      ∑ k ∈ Finset.Icc 1 (2 * m),
        χ k * quadraticPhase m k *
          weightedPolynomial (4 * m) (saddleExponential m x k) := by
  unfold weightedGaussFourier gaussCoefficient weightedPolynomial
  exact weightedPolynomial_sum_swap
    (Finset.Icc 1 (2 * m))
    (fun k => χ k * quadraticPhase m k)
    (fun k => saddleExponential m x k)
    (4 * m)

/-- The weighted Fourier sum is the explicit finite sum of the manuscript's
Gauss-type sums. -/
theorem weightedGaussFourier_eq_gaussSums
    (m : ℕ) (χ : ℕ → ℂ) (x : ℂ) :
    weightedGaussFourier m χ x =
      ∑ r ∈ Finset.range (4 * m + 1),
        beta (4 * m) r *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) *
            gaussSum m χ r := by
  unfold weightedGaussFourier
  apply Finset.sum_congr rfl
  intro r hr
  rw [gaussCoefficient_eq_phase_mul_gaussSum]
  ring

/-- The finite Fourier identity for the complete cotangent kernel, with the
pole exclusion stated explicitly. -/
theorem exponentialKernel_fourier_identity
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (x : ℂ)
    (hz : ∀ k ∈ Finset.Icc 1 (2 * m), saddleExponential m x k ≠ 1) :
    (Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
        cotangentKernel m χ x / (2 * (Real.pi : ℂ) * Complex.I) =
      (1 / (2 * (m : ℂ))) *
        (∑ r ∈ Finset.range (4 * m + 1),
          beta (4 * m) r *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x / (m : ℂ)) *
              gaussSum m χ r) := by
  rw [exponentialKernel_weightedPolynomial m hm χ x hz,
    ← weightedGaussFourier_eq_polynomial_sum,
    weightedGaussFourier_eq_gaussSums]


#print axioms beta_eq_on_prefix
#print axioms weightedPolynomial_succ
#print axioms weightedPolynomial_identity
#print axioms saddleExponential_period
#print axioms cotangent_eq_exponential_ratio
#print axioms cotangentKernel_eq_exponential
#print axioms gaussCoefficient_eq_phase_mul_gaussSum
#print axioms weightedPolynomial_sum_swap
#print axioms exponentialKernel_weightedPolynomial
#print axioms weightedGaussFourier_eq_polynomial_sum
#print axioms weightedGaussFourier_eq_gaussSums
#print axioms exponentialKernel_fourier_identity

end DirichletHeat.C0.FiniteFourier

end
