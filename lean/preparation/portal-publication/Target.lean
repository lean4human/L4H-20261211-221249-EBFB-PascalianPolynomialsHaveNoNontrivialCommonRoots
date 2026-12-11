import Mathlib

def wishpool_target_prop : Prop :=
  let pascalian (r : ℕ) (z : ℂ) : ℂ :=
    Finset.sum (Finset.range (r + 1)) (fun j =>
      (↑(Nat.choose r ((r - j) / 2)) : ℂ) * z ^ (r - j))
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ z : ℂ, pascalian n z = 0 → pascalian (n - k) z = 0 → z = -1
