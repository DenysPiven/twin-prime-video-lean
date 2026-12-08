/-
The video's proof, written as a full submission (no `sorry`).

THIS FILE DOES NOT COMPILE, ON PURPOSE.
It is not part of `lake build`. Check it with:

    lake env lean FailingStep.lean

Lean accepts every step up to the two lines marked `>>> GAP <<<`, and rejects
exactly those. Both errors say the same thing:

  we have:  no divisor d BELOW some bound covers index n
            (6n-1 and 6n+1 survive a finite sieve)
  we need:  no divisor d AT ALL covers index n
            (6n-1 and 6n+1 are both prime)

Nothing in the video gets from the first statement to the second.
-/
import TwinPrimeVideo

open TwinPrimeVideo

-- Attempt 1: the video's chain of reasoning. The only missing input is VideoKeyStep.
theorem attempt1 : {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  apply video_argument
  -- remaining goal: VideoKeyStep
  intro cover finite_stages L
  -- "every finite stage of the sieve leaves survivors" is all the video has:
  obtain ⟨n, hn, h⟩ := finite_stages L L
  refine ⟨n, hn, fun d => ?_⟩
  -- `h` only says ¬ cover d n for d < L. We need it for EVERY d.
  exact h d -- >>> GAP <<< error: `h d` has type `d < L → ¬cover d n`, expected `¬cover d n`

-- Attempt 2: the video's claim taken literally for the real sieve:
-- "no finite prime set gives 100% composites, so there is no limit".
theorem attempt2 : {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro L
  -- n survives every divisor below 6L + 2 (true, proven in TwinPrimeVideo.lean)
  obtain ⟨n, hnL, hn⟩ := finite_stage_survivors (6 * L + 2) (L + 1)
  -- but `uncovered_is_twin` needs n to survive EVERY divisor
  have ⟨h1, h2⟩ := uncovered_is_twin n (by omega) hn -- >>> GAP <<< `hn : ∀ d < 6L+2, …` given, `∀ d, …` expected
  exact ⟨6 * n - 1, ⟨h1, by rwa [show 6 * n - 1 + 2 = 6 * n + 1 by omega]⟩, by omega⟩
