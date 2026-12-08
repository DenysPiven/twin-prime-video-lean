# Twin Prime Video: a Lean 4 check

A Lean 4 formalization of the argument in the YouTube video
[Twin Prime Conjecture Proof](https://www.youtube.com/watch?v=V-xD1NReWZo).

**Result:** Lean accepts every lemma the argument builds on. The last step, the one
that turns them into a proof of the conjecture, does not compile. It is also
provably false as a general rule.

## Where it breaks

Video, 21:47 – 22:08: *"no finite prime set gives 100% composites, a larger prime set
will not work either, therefore no limit exists."*

What the sieve shows is that some index `n` survives every prime up to `P`, so
`6n−1` and `6n+1` have no prime factor up to `P`.

For the conclusion you need `6n−1` and `6n+1` to have no prime factor at all,
so both are prime.

The video doesn't connect these two. See:

- [`FailingStep.lean` line 32](FailingStep.lean#L32) and
  [line 42](FailingStep.lean#L42): the video's proof written out in full. The lines
  marked `>>> GAP <<<` are the only ones Lean rejects.
- [`TwinPrimeVideo.lean` line 129](TwinPrimeVideo.lean#L129): `VideoKeyStep`, the
  final step stated as an inference rule ("every finite sieve stage leaves survivors ⇒
  the full sieve leaves survivors").
- [`TwinPrimeVideo.lean` line 150](TwinPrimeVideo.lean#L150): `video_key_step_false`
  proves that rule is false. Let stage `d` remove only index `d`. Then every finite
  stage leaves infinitely many survivors, but the full sieve leaves none.

A concrete number: `n = 60` survives every K alpha / K beta class for 5, 7, 11, 13, 17,
but `6·60+1 = 361 = 19²`. In one period of 5·7·11·13·17 = 85,085 indices, 22,275 survive
and only 4,632 of them are twin pairs.

## Files

| File | What it contains | Status |
|---|---|---|
| [`TwinPrimeVideo.lean`](TwinPrimeVideo.lean) | Main file (Mathlib). Part 1 has the correct lemmas from the video: 6n±1, the two classes per prime, CRT count, finite-stage survivors, and "no divisor at all ⇒ twin pair". Part 2 states the final step as `VideoKeyStep`. Part 3 refutes it. Part 4 gives counterexamples. Part 5 has the open conjecture (`sorry`). | builds |
| [`TwinPrimeVideoCore.lean`](TwinPrimeVideoCore.lean) | The same argument in plain Lean, with no Mathlib. It runs in the browser. | builds |
| [`SqrtSieve.lean`](SqrtSieve.lean) | `twin_primes_iff_sqrt_sieve`. Running the video's sieve only up to √(6n+1) is *equivalent* to the conjecture, so any repair of the argument has to prove the conjecture itself. | builds |
| [`FailingStep.lean`](FailingStep.lean) | The video's proof with no `sorry`. | fails on purpose, 2 errors |

The only `sorry` is the open conjecture itself. Every other theorem depends only on
the standard axioms `propext`, `Classical.choice` and `Quot.sound` (printed by
`#print axioms` at the end of each file).

## Getting started with Lean

**No install (5 minutes).** Open [live.lean-lang.org](https://live.lean-lang.org), paste
[`TwinPrimeVideoCore.lean`](TwinPrimeVideoCore.lean), and wait for it to check. Click any
line to see the proof state in the right panel. Change a line to see how Lean reacts.

**Local setup (about 30 minutes, mostly downloads).**

1. Install [VS Code](https://code.visualstudio.com) and the **Lean 4** extension. It offers
   to install `elan`, the Lean version manager. Or install it by hand:
   ```bash
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
   ```
2. Clone and build:
   ```bash
   git clone https://github.com/DenysPiven/twin-prime-video-lean.git
   cd twin-prime-video-lean
   lake exe cache get   # downloads prebuilt Mathlib, avoids an hours-long compile
   lake build
   ```
3. Open the folder in VS Code and open any `.lean` file. The *Lean Infoview* panel shows
   goals and errors as you move the cursor.
4. See the gap yourself:
   ```bash
   lake env lean FailingStep.lean
   ```

**Learning path.**

- [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4). Proofs about ℕ in the browser, one tactic at a time. The best first hour.
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/). Real math with Mathlib, including a chapter on number theory.
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/). How the language itself works.
- [Lean Zulip](https://leanprover.zulipchat.com), the `#new members` stream. People there answer beginner questions quickly.

## Submitting a proof

The conjecture is stated in Lean 4 in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
and listed as an open problem at
[lefttosolve.com/p/TwinPrimes.twin_primes](https://lefttosolve.com/p/TwinPrimes.twin_primes).
If you replace the `sorry` in Part 5 of `TwinPrimeVideo.lean` with a proof that `lake build`
accepts, the proof is correct, with no peer review needed. The statement is identical to
the one on that site.
