/-
The "rescue" condition for the video's sieve.
The video's index sieve, run only up to √(6n+1), is EXACTLY the twin prime
conjecture: surviving the sieve below the square root is the same as being a
twin pair. So any rescue of the video must prove the conjecture itself.
-/
import Mathlib

namespace TwinPrimeAngles

/-- Index n survives every trial divisor d with d² ≤ 6n+1. -/
def SqrtSurvivor (n : ℕ) : Prop :=
  ∀ d, 2 ≤ d → d * d ≤ 6 * n + 1 → ¬ d ∣ 6 * n - 1 ∧ ¬ d ∣ 6 * n + 1

theorem prime_of_no_small_divisor {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ d, 2 ≤ d → d * d ≤ m → ¬ d ∣ m) : m.Prime := by
  by_contra hp
  have hq := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact h _ hq.two_le (by nlinarith [hsq]) (Nat.minFac_dvd m)

theorem no_small_divisor_of_prime {m : ℕ} (hm : m.Prime) :
    ∀ d, 2 ≤ d → d * d < m * m → ¬ d ∣ m := by
  intro d hd hlt hdvd
  rcases hm.eq_one_or_self_of_dvd d hdvd with h | h
  · omega
  · subst h; omega

/-- The video's sieve up to the square root is equivalent to the conjecture. -/
theorem twin_primes_iff_sqrt_sieve :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ↔ ∀ L, ∃ n ≥ L, SqrtSurvivor n := by
  constructor
  · intro hinf L
    obtain ⟨p, ⟨hp, hp2⟩, hpL⟩ := hinf.exists_gt (6 * L + 5)
    -- p > 3 and p + 2 prime force p ≡ 5 (mod 6)
    have h2 : ¬ 2 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
    have h3 : ¬ 3 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
    have h3' : ¬ 3 ∣ p + 2 := fun h => by
      rcases hp2.eq_one_or_self_of_dvd 3 h with h | h <;> omega
    have a2 : p % 2 ≠ 0 := fun e => h2 (Nat.dvd_of_mod_eq_zero e)
    have a3 : p % 3 ≠ 0 := fun e => h3 (Nat.dvd_of_mod_eq_zero e)
    have a3' : (p + 2) % 3 ≠ 0 := fun e => h3' (Nat.dvd_of_mod_eq_zero e)
    have hmod : p % 6 = 5 := by
      have b2 : p % 6 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
      have b3 : p % 6 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
      have b3' : (p + 2) % 3 = (p % 3 + 2) % 3 := by rw [Nat.add_mod]
      have : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
      interval_cases h : p % 6 <;> omega
    refine ⟨(p + 1) / 6, by omega, fun d hd hdd => ?_⟩
    have e1 : 6 * ((p + 1) / 6) - 1 = p := by omega
    have e2 : 6 * ((p + 1) / 6) + 1 = p + 2 := by omega
    rw [e1, e2]; rw [e2] at hdd
    exact ⟨no_small_divisor_of_prime hp d hd (by nlinarith),
      no_small_divisor_of_prime hp2 d hd (by nlinarith)⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro L
    obtain ⟨n, hnL, hn⟩ := h (L + 1)
    refine ⟨6 * n - 1, ⟨?_, ?_⟩, by omega⟩
    · exact prime_of_no_small_divisor (by omega)
        fun d hd hdd => (hn d hd (by omega)).1
    · rw [show 6 * n - 1 + 2 = 6 * n + 1 by omega]
      exact prime_of_no_small_divisor (by omega) fun d hd hdd => (hn d hd hdd).2

end TwinPrimeAngles

#print axioms TwinPrimeAngles.twin_primes_iff_sqrt_sieve
