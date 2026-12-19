# Alternating oracle machines, relativized polynomial hierarchy, and weak oracle machines

Over the binary alphabet $\Sigma = \{0,1\}$, an *oracle* is a subset $A \subseteq \{0,1\}^*$. A *Turing machine with oracle $A$* is a Turing machine equipped to ask membership queries of whether a string $x \in \{0,1\}^*$ belongs to $A$, with each query answered correctly in one time step.

An *alternating Turing machine* (ATM) is a nondeterministic Turing machine whose states each carry one of four labels: halting states are labeled accept or reject, and non-halting states are labeled $\land$ or $\lor$, with at most two possible next configurations from any configuration. On an input $x \in \{0,1\}^*$, the computation forms a directed tree whose interior nodes are labeled $\land$ or $\lor$ and whose leaves are labeled accept or reject. Replacing accept by $1$ and reject by $0$ and evaluating $\land$ and $\lor$ as Boolean connectives assigns a Boolean value to the root, and the machine *accepts* $x$ if and only if the root evaluates to $1$.

For an integer $i \ge 1$, a *$\Sigma_i^p$-machine* is an ATM starting in a state labeled $\lor$ such that every path from the root to a leaf has length bounded by a polynomial in the input length and contains at most $i$ consecutive alternating runs of $\land$ and $\lor$ states.

Allowing the alternating machine access to an oracle $A \subseteq \{0,1\}^*$ defines, for each integer $i \ge 1$, the relativized class $\Sigma_i^{p,A}$ of languages accepted by polynomial-time $\Sigma_i^p$-machines with oracle $A$ (having at most $i$ alternating runs along any computation path), and the relativized polynomial-time hierarchy

$$
\mathrm{PH}^A = \bigcup_{i=1}^\infty \Sigma_i^{p,A}.
$$

Similarly, $\mathrm{PSPACE}^A$ is the class of languages accepted in polynomial space by a Turing machine with oracle $A$.

A *weak oracle machine* is an oracle machine that asks at most one oracle query on each computation branch, and asks that query at the end of the branch.

## Depends on

None.

## Proof depends on

None.

## Sources

- Johan Håstad, [*Computational Limitations for Small-Depth Circuits*](https://people.kth.se/~johanh/thesis.pdf), author's book manuscript based on his 1986 MIT Ph.D. thesis, §1.4 (relativized classes defined as the unrelativized ones, printed p. 7, and $\mathrm{PH} = \bigcup_{i=1}^\infty \Sigma_i^p$, printed p. 8), §2.1 (binary alphabet, printed p. 11), and §7.1 (definitions of oracle Turing machines, alternating Turing machines, $\Sigma_i^p$-machines, $\Sigma_i^{p,A}$, $\mathrm{PH}^A$, $\mathrm{PSPACE}^A$, and weak oracle machines, printed pp. 51–53); §7.1, printed p. 52, prints $\mathrm{PH}^A$ as the union from $i = 0$; the page starts the levels at $i = 1$, the indexing of §1.4; published as *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987 (not read; unverified).
- A. K. Chandra, D. C. Kozen and L. J. Stockmeyer, "Alternation", *Journal of the ACM* 28(1):114–133, 1981 (not read; unverified), cited in Håstad §7.1, printed p. 51, for alternating Turing machines.
- L. J. Stockmeyer, "The polynomial-time hierarchy", *Theoretical Computer Science* 3:1–22, 1977 (not read; unverified), cited in Håstad §7.1, printed p. 51, for the polynomial-time hierarchy.
