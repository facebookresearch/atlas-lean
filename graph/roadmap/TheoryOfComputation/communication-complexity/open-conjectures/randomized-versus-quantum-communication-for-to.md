# Polynomial relation between randomized and quantum communication for total functions

For partial two-party functions, quantum communication can be exponentially cheaper than randomized communication. The open question asks whether every total Boolean function has randomized communication complexity bounded by a polynomial in its quantum communication complexity.

For $n \ge 1$ let $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ be total. Let $R(f)$ be the randomized communication complexity with error $1/3$, where a randomized protocol is a probability distribution over deterministic protocols (shared public randomness) and its cost is the largest depth in its support. Let $Q(f)$ be the least number of qubits exchanged by a two-party quantum protocol, without prior shared entanglement, that outputs $f(x, y)$ with probability at least $2/3$ on every input $(x, y)$, and let $Q^{*}(f) \le Q(f)$ be the same quantity when the parties may share an arbitrary entangled state before the protocol starts.

**Question.** Is there a constant $C$ such that for every $n \ge 1$ and every total $f$,

$$
R(f) \le C\,\bigl(1 + Q(f)\bigr)^{C} \ ?
$$

The same question with $Q^{*}$ in place of $Q$ is also open, and a positive answer for $Q^{*}$ implies a positive answer for $Q$. The term $1 + Q(f)$ makes the inequality meaningful for constant functions. Totality matters: for some partial functions the gap is exponential.

## Depends on

- [Randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)

## Proof depends on

None.

## What would settle it

A simulation of every quantum protocol for a total function by a randomized protocol with polynomial overhead settles it positively. A family of total functions with $R(f)$ superpolynomial in $Q(f)$ refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Raz gave an exponential separation for a partial function. For total functions, the disjointness function gives a quadratic separation, since its quantum complexity is $\Theta(\sqrt{n})$ by Razborov while its randomized complexity is $\Theta(n)$; Anshu, Belovs, Ben-David, Göös, Jain, Kothari, Lee and Santha gave the first superquadratic separation, with a power $2.5$ gap. No superpolynomial separation for a total function is known in the cited sources.

## Sources

- A. Anshu, A. Belovs, S. Ben-David, M. Göös, R. Jain, R. Kothari, T. Lee and M. Santha, "Separations in communication complexity using cheat sheets and information complexity", FOCS 2016; [arXiv:1605.01142](https://arxiv.org/abs/1605.01142).
- H. Buhrman, R. Cleve, S. Massar and R. de Wolf, "Nonlocality and communication complexity", *Reviews of Modern Physics* 82 (2010); [arXiv:0907.3584](https://arxiv.org/abs/0907.3584).
- A. A. Razborov, "Quantum communication complexity of symmetric predicates", *Izvestiya: Mathematics* 67 (2003); arXiv:quant-ph/0204025v2.
- R. Raz, "Exponential separation of quantum and classical communication complexity", Proceedings of the 31st ACM Symposium on Theory of Computing (1999).
