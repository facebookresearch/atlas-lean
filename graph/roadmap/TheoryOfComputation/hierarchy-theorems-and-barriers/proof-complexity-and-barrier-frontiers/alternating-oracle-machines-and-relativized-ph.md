# Alternating oracle machines, relativized polynomial hierarchy, and weak oracle machines

Over the binary alphabet $\Sigma = \{0,1\}$, an *oracle* is a subset $A \subseteq \{0,1\}^*$. A *Turing machine with oracle $A$* is a Turing machine equipped to ask membership queries of whether a string $x \in \{0,1\}^*$ belongs to $A$, with each query answered correctly in one time step.

An *alternating Turing machine* (ATM) is a nondeterministic Turing machine whose states each carry one of four labels: halting states are labeled accept or reject, and non-halting states are labeled $\land$ or $\lor$, with at most two possible next configurations from any configuration. On an input $x \in \{0,1\}^*$, the computation forms a directed tree whose interior nodes are labeled $\land$ or $\lor$ and whose leaves are labeled accept or reject. When this computation tree is finite (every branch halts), replacing accept by $1$ and reject by $0$ and evaluating $\land$ and $\lor$ bottom-up as Boolean connectives assigns a Boolean value to the root, and the machine *accepts* $x$ if and only if the root evaluates to $1$.

For an integer $i \ge 1$, a *$\Sigma_i^p$-machine* is an ATM starting in a state labeled $\lor$ for which there exists a polynomial $p$ such that on every input $x \in \{0,1\}^*$, every computation branch halts within $p(|x|)$ steps (so the computation tree on $x$ is finite and every branch has length at most $p(|x|)$) and contains at most $i$ consecutive alternating runs of $\land$ and $\lor$ states.

Allowing the alternating machine access to an oracle $A \subseteq \{0,1\}^*$ defines, for each integer $i \ge 1$, the relativized class $\Sigma_i^{p,A}$ of languages accepted by $\Sigma_i^p$-machines with oracle $A$ (for which one polynomial $p$ bounds every computation branch on every input $x$ and every branch has at most $i$ alternating runs), and the relativized polynomial-time hierarchy

$$
\mathrm{PH}^A = \bigcup_{i=1}^\infty \Sigma_i^{p,A}.
$$

Similarly, $\mathrm{PSPACE}^A$ is the class of languages accepted in polynomial space by a Turing machine with oracle $A$, where the read/write oracle query tape counts toward the space bound.

A *weak oracle machine* is an oracle machine $M$ that, for every oracle $A \subseteq \{0,1\}^*$, asks at most one oracle query on each computation branch and halts immediately upon receiving either answer (accepting or rejecting directly according to that answer).

## Depends on

None.

## Proof depends on

None.

## Sources

- Johan Håstad, [*Computational Limitations for Small-Depth Circuits*](https://people.kth.se/~johanh/thesis.pdf), author's book manuscript based on his 1986 MIT Ph.D. thesis, §1.4 (relativized classes defined as the unrelativized ones, printed p. 7, and $\mathrm{PH} = \bigcup_{i=1}^\infty \Sigma_i^p$, printed p. 8), §2.1 (binary alphabet, printed p. 11), and §7.1 (definitions of oracle Turing machines, alternating Turing machines, $\Sigma_i^p$-machines, $\Sigma_i^{p,A}$, $\mathrm{PH}^A$, $\mathrm{PSPACE}^A$, and weak oracle machines, printed pp. 51–53, and Lemma 7.2, printed pp. 54–55). Departures made explicit here: §7.1 (printed p. 52) prints $\mathrm{PH}^A$ as the union from $i = 0$ (this page starts at $i = 1$, matching §1.4), phrases the time bound as each root-to-leaf path having polynomial length (this page restricts bottom-up evaluation to finite computation trees and requires one polynomial $p$ bounding every branch on every input $x$), states weak oracle machines as asking at most one query at the end of each branch (this page states explicitly that weakness holds for every oracle $A$ with either answer ending the branch, as used in the proof of Lemma 7.2, pp. 54–55), and leaves the query-tape space convention for $\mathrm{PSPACE}^A$ implicit (this page counts the read/write oracle tape toward the space bound as its own convention; see the Arora and Barak entry). Published as *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987 (not read; unverified).
- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007, Definitions 3.6, 4.1 and 4.5, pp. 70, 76 and 78 (oracle Turing machines with a read/write oracle tape, Definition 3.6, p. 70; space counted over all non-blank cells except those of the read-only input tape, Definition 4.1, p. 76; $\mathrm{PSPACE}$, Definition 4.5, p. 78). The draft does not define $\mathrm{PSPACE}^A$; counting the oracle tape toward its space bound is this page's convention, applying Definition 4.1 to oracle machines.
- A. K. Chandra, D. C. Kozen and L. J. Stockmeyer, "Alternation", *Journal of the ACM* 28(1):114–133, 1981 (not read; unverified), cited in Håstad §7.1, printed p. 51, for alternating Turing machines.
- L. J. Stockmeyer, "The polynomial-time hierarchy", *Theoretical Computer Science* 3:1–22, 1977 (not read; unverified), cited in Håstad §7.1, printed p. 51, for the polynomial-time hierarchy.
