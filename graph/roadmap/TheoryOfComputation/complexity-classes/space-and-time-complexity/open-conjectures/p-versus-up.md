# The P versus UP question

Is every language accepted by an unambiguous nondeterministic polynomial-time machine decidable in deterministic polynomial time? The question asks whether $\mathsf{P} = \mathsf{UP}$; by Grollmann and Selman, $\mathsf{P} \ne \mathsf{UP}$ holds exactly when worst-case injective one-way functions exist.

A language $L \subseteq \{0,1\}^*$ is in $\mathsf{UP}$ when some nondeterministic polynomial-time multitape Turing machine $M$ has exactly one accepting computation path on every $x \in L$ and no accepting path on every $x \notin L$. Then $\mathsf{P} \subseteq \mathsf{UP} \subseteq \mathsf{NP}$.

**Question.** Is $\mathsf{P} = \mathsf{UP}$? The conjecture is $\mathsf{P} \ne \mathsf{UP}$.

Call a function $f : \{0,1\}^* \to \{0,1\}^*$ a *worst-case one-way function* when it is injective, computable in deterministic polynomial time, honest (there is a polynomial $q$ with $|x| \le q(|f(x)|)$ for every $x$), and not invertible in polynomial time: no deterministic polynomial-time machine maps every $y$ in the range of $f$ to $f^{-1}(y)$. Grollmann and Selman prove that $\mathsf{P} \ne \mathsf{UP}$ if and only if a worst-case one-way function exists.

## Depends on

- [The complexity class P](../../the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

- A deterministic polynomial-time algorithm for every $\mathsf{UP}$ language, equivalently a uniform way to invert every honest injective polynomial-time function in polynomial time, would prove $\mathsf{P} = \mathsf{UP}$.
- An explicit worst-case one-way function with a proof of its hardness would prove $\mathsf{P} \ne \mathsf{UP}$, and hence $\mathsf{P} \ne \mathsf{NP}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The question sits between known statements: $\mathsf{P} = \mathsf{NP}$ implies $\mathsf{P} = \mathsf{UP}$, and relative to the $\mathsf{PSPACE}$-complete oracle of Baker, Gill and Solovay all three classes coincide. For the promise version of unambiguity, Valiant and Vazirani give a randomized polynomial-time reduction from SAT to formulas with at most one satisfying assignment, so a polynomial-time algorithm for unique satisfiability under that promise would give $\mathsf{NP} = \mathsf{RP}$.

## Sources

- L. G. Valiant, "Relative complexity of checking and evaluating", *Information Processing Letters* 5(1) (1976), 20–23, https://doi.org/10.1016/0020-0190(76)90097-1.
- J. Grollmann and A. L. Selman, "Complexity measures for public-key cryptosystems", *SIAM Journal on Computing* 17(2) (1988), 309–335, https://doi.org/10.1137/0217018.
- A. L. Selman, "A survey of one-way functions in complexity theory", *Mathematical Systems Theory* 25(3) (1992), 203–221, https://doi.org/10.1007/BF01374525.
- L. G. Valiant and V. V. Vazirani, "NP is as easy as detecting unique solutions", *Theoretical Computer Science* 47 (1986), 85–93, https://doi.org/10.1016/0304-3975(86)90135-0.
- T. Baker, J. Gill and R. Solovay, "Relativizations of the P =? NP question", *SIAM Journal on Computing* 4(4) (1975), 431–442, https://doi.org/10.1137/0204037.
