/-
The mirror test.

Take the video's argument and change ONE thing: instead of the pair (6k-1, 6k+1),
sieve the single number k. Prime p now removes one class (k ≡ 0 mod p) instead of
two. Everything else is word for word the same:

  * the pattern for a prime set S repeats with period ∏ p          (CRT)
  * the missing ratio is M = ∏ (p-1)/p, which is > 0 for every finite S
  * so the existing ratio E = 1 - M is < 1 for every finite S
  * "so no set of primes, even infinitely many, covers every k ≥ l"
  * "therefore there are infinitely many k ≥ 2 divisible by NO prime"

The last line is absurd: every k ≥ 2 has a prime factor. Lean confirms both
halves below. So the step "E < 1 for every finite set ⇒ not everything is
covered by all primes together" is not a valid step, here or in the video.
-/
import Mathlib

namespace Mirror

/-- Stage p of the mirror sieve: prime p covers index k when p divides k. -/
def Cover (p k : ℕ) : Prop := p.Prime ∧ p ∣ k

/-- Same as in the video: every finite stage (all primes < m) leaves survivors
    beyond any bound L. Here k = m!·(L+1) + 1. -/
theorem finite_stage_survivors :
    ∀ m L, ∃ k, k ≥ L ∧ ∀ p, p < m → ¬ Cover p k := by
  intro m L
  have hf := Nat.factorial_pos m
  refine ⟨m.factorial * (L + 1) + 1, by nlinarith, ?_⟩
  rintro p hpm ⟨hp, hdvd⟩
  have h1 : p ∣ m.factorial * (L + 1) :=
    Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos hpm.le) _
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- Yet with all primes together, nothing from 2 on survives. -/
theorem everything_is_covered : ∀ k, 2 ≤ k → ∃ p, Cover p k := by
  intro k hk
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  exact ⟨p, hp, hdvd⟩

/-- So the video's conclusion, applied to the mirror sieve, is false:
    the "limit" l = 2 exists even though E < 1 at every finite stage. -/
theorem mirror_conclusion_false :
    ¬ ∀ L, ∃ k, k ≥ L ∧ ∀ p, ¬ Cover p k := by
  intro h
  obtain ⟨k, hk, hno⟩ := h 2
  obtain ⟨p, hp⟩ := everything_is_covered k hk
  exact hno p hp

end Mirror

#print axioms Mirror.finite_stage_survivors
#print axioms Mirror.mirror_conclusion_false
