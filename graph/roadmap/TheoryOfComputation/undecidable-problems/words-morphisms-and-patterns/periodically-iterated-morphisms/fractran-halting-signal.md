# Signaling Fractran halting with an infinite binary output

From any Fractran program $F$ one can effectively construct a Fractran program $G$ whose run on $2$ produces an infinite binary word. If $F$ never halts on $2$, the word consists entirely of zeros. If $F$ halts on $2$, the word consists of a finite string of zeros followed by ones forever. Here a run emits $0$ on a multiple of $3$, $1$ on a multiple of $5$ not divisible by $3$, and nothing otherwise.

Endrullis and Hendriks rename the primes of $F$, using $7$ for the input prime $2$ and avoiding $2,3,5$ in the renamed program. They prepend the fraction $(3\cdot7)/2$ and append $5/3$ and $1/1$, in that order. The initial fraction starts the simulation with a factor of $3$ marking zero output. The last two fractions switch to one output and repeat it once no fraction of the simulated program applies.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)
- [The binary output of a Fractran program](binary-output-of-fractran.md)

## Proof depends on

- [Renaming the primes of a Fractran program](renaming-fractran-primes.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Remark 2.4 and the construction in the proof of Theorem 4.15.
