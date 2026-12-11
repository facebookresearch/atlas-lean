# Fractran simulation of a Turing machine step and of halting

Let $M$ be a unary Turing machine whose defined transitions change state. Use the primes of its [Fractran program](fractran-program-of-a-unary-machine.md) $P_M$. For a configuration $c=(q,t)$, where $t(i)$ is the symbol $i$ places from the head (positive to the right), define its code by

$$
n_c=a^L p_q h^H b^R,\qquad
L=\sum_{i\ge0}2^i t(-1-i),\quad H=t(0),\quad R=\sum_{i\ge0}2^i t(1+i).
$$

The sums are finite because the tape has finite support. The cell nearest the head on each side supplies the lowest binary digit of the corresponding exponent.

**Simulation lemma.** For every pair of configurations $c_1,c_2$, if $c_1$ takes one machine step to $c_2$, then $P_M$ takes $n_{c_1}$ to $n_{c_2}$ in zero or more Fractran steps. If $c_1$ has no machine successor, then $P_M$ halts on $n_{c_1}$: some iterate of its partial step function is undefined. This second assertion does not require the very first Fractran step to be undefined.

## Depends on

- [Uniform halting for unary Turing machines](unary-machine-uniform-halting.md)
- [The Fractran program of a unary Turing machine](fractran-program-of-a-unary-machine.md)
- [Fractran programs](fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=9), Definition 2.7 (configuration code), Lemma 2.8(i)–(ii) and its proof.
