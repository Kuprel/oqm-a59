import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Depth-one energy of the ordered-tuple pure q-spin model

We start with the exact finite-size formula in Khan, Boulebnane, Larson
and Shaydulin (arXiv:2612.19258v1, (56)-(57)), with ξ(u) = u^q / q.
`walk` evaluates the recursion for the weights P by acting on the test
function, starting at zero. We conjugate the moment to use +Im.
-/

noncomputable section

namespace A59
open Real Filter Topology

/-- Average of f after k more draws, starting with i sites of odd multiplicity.
The transition i → i-1 occurs with probability i/n, i → i+1 otherwise. -/
def walk (n : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | k+1, i => (1 - (i:ℝ)/n) * walk n f k (i+1) + (i:ℝ)/n * walk n f k (i-1)

/-- Gaussian damping at Hamming distance d. -/
def damp (q n : ℕ) (γ : ℝ) (d : ℕ) : ℝ :=
  exp (γ^2 / q * ((n:ℝ) * ((1 - 2 * (d:ℝ) / n)^q - 1)))

/-- The single-site polynomial with a multiplier on its d-th binomial term. -/
def moment (w : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (j+1),
    ((sin x : ℂ) * Complex.I)^d * (cos x : ℂ)^(j-d) * (j.choose d : ℂ) * (w d : ℂ)

/-- Depth-one expected energy per spin in (56)-(57), for q,n positive. -/
def energy (q n : ℕ) (γ β : ℝ) : ℝ :=
  2 * γ / q * walk n (fun j => (moment (damp q n γ) (2 * β) j).im) q 0

def z (γ x : ℝ) : ℂ :=
  (cos x : ℂ) + (exp (-(2 * γ^2)) * sin x : ℝ) * Complex.I

/-- The formula to be proved equal to the limit of the finite energies. -/
def thermo (q : ℕ) (γ β : ℝ) : ℝ :=
  2 * γ / q * (z γ (2 * β) ^ q).im

end A59
