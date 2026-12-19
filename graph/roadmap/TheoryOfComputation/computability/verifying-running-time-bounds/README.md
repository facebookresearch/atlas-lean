# Verifying running-time bounds of Turing machines

A fixed bound and a class of bounds give different verification problems. For a fixed $T : \mathbb N\to\mathbb R_{\ge0}$, multi-tape verification is undecidable exactly when $T(n)\ge n+1$ for every $n$. For one-tape machines this inequality together with $T(n)=\Omega(n\log n)$ suffices for undecidability.

For a fixed class containing arbitrarily large constant functions, neither model admits an algorithm to decide whether **some** member of the class bounds a given machine on **all** inputs. This includes constant-time verification: the existence of a bound is in question, not the value of a supplied constant.

## Verification problems

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Verifying a time bound for multi-tape machines is undecidable exactly when T(n) ≥ n+1](verifying-a-time-bound-for-multi-tape-machines.md)
- [Verifying a time bound T(n) ≥ n+1 of order Ω(n log n) for one-tape machines is undecidable](verifying-an-n-log-n-time-bound-for-one-tape.md)

## Multi-tape class verification

- [Undecidability of multi-tape time-bound class verification](multi-tape-class-verification-undecidable.md)
- [Polynomial, exponential, and big-O time verification for multi-tape machines](multi-tape-polynomial-exponential-and-big-o-verification.md)
- [Constant-time verification is undecidable for multi-tape machines](multi-tape-constant-time-verification.md)

## One-tape class verification

- [Undecidability of one-tape time-bound class verification](one-tape-class-verification-undecidable.md)
- [Polynomial, exponential, and big-O time verification for one-tape machines](one-tape-polynomial-exponential-and-big-o-verification.md)
- [Constant-time verification is undecidable for one-tape machines](one-tape-constant-time-verification.md)

## Halting problems and reductions

- [The machine–input halting problem used in the empty-input reduction](halting-on-machine-input-pairs.md)
- [Halting on the empty input is undecidable for one-tape machines](one-tape-halting-on-empty-input.md)
- [A time bound below the input-reading threshold forces constant time](subthreshold-bound-forces-constant-time.md)
- [A multi-tape time-bound reduction from nonhalting](multi-tape-nonhalting-time-reduction.md)
- [A one-tape time-bound reduction from nonhalting](one-tape-nonhalting-time-reduction.md)

## Running-time predicates

- [Bounded single-tape halting](halts-within-time.md)
- [Mono](mono.md)
- [Halts On](halts-on.md)
- [Halts Within Time](halts-within-time-2.md)
- [Not halts Within Time zero](not-halts-within-time-zero.md)
- [Uniform single-tape time bound](time-bounded-by.md)
- [Mono](mono-2.md)
- [Real single-tape time bound](time-bounded-by-real.md)
- [Mono](mono-3.md)
- [Time Bounded By Real iff](time-bounded-by-real-iff.md)
- [Single-tape verification for a class of bounds](time-bounded-by-class.md)
- [Real multi-tape time bound](time-bounded-by-real-2.md)
- [Time Bounded By Real iff](time-bounded-by-real-iff-2.md)
- [Fixed-bound multi-tape verification](time-bounded-by-real-3.md)
- [Multi-tape verification for a class of bounds](time-bounded-by-class-2.md)
- [Time Bounded By Real iff eval Steps](time-bounded-by-real-iff-eval-steps.md)
