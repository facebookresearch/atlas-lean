# Etessami–Yannakakis: Nash equilibria of three-player games are FIXP-complete

Computing a Nash equilibrium of a finite game with three or more players is complete for FIXP, the class of fixed-point problems of functions given by algebraic circuits; its approximation, decision and partial-computation versions are complete for the associated discrete classes, and the decision version is SQRT-SUM-hard and PosSLP-hard.

**Theorem (Etessami and Yannakakis, 2010).** A *FIXP instance* consists of a nonempty bounded convex polytope $D_I$, given by rational linear inequalities, and an algebraic circuit $C_I$ (a straight-line program) with rational constants and gates $+, -, \ast, /, \max, \min$ and $k$-th roots, both computable from the instance $I$ in polynomial time, such that on every input $x \in D_I$ all gates are defined (no division by zero, no even root of a negative number) and $C_I(x) = F_I(x) \in D_I$; the solutions of $I$ are the fixed points of $F_I$, which exist by Brouwer's theorem. FIXP is the class of real-valued search problems reducible to such fixed-point problems by *SL-reductions*: a polynomial-time map $f$ on instances together with a map $g$ on solutions each of whose coordinates is $x_i = a_i y_j + b_i$ for one coordinate $y_j$ and rationals $a_i, b_i$ computable from $I$ in polynomial time. With each such search problem, with solution set $\mathrm{Sol}(I)$, are associated discrete problems in the Turing machine model, all with rational data in binary: the *(strong) approximation problem* (given $I$ and a rational $\varepsilon > 0$, output a rational vector $x$ with $\|x - x^*\|_\infty \le \varepsilon$ for some $x^* \in \mathrm{Sol}(I)$); the *partial computation problem* (given $I$ and an integer $k \gt 0$ in unary, output the first $k$ bits after the binary point of the coordinates of some solution); and the *decision problem* (given $I$, a coordinate and a rational $r$, answer Yes if $x_1 \ge r$ for every solution, No if $x_1 \lt r$ for every solution, either answer being correct when solutions of both kinds exist). These are relations between inputs and acceptable outputs; complexity is measured in $|I|$ and in the bit lengths of $\varepsilon$, $k$ and $r$, and no running time is part of their definition. $\mathrm{FIXP}_a$, $\mathrm{FIXP}_{pc}$ and $\mathrm{FIXP}_d$ denote the classes of discrete problems reducible in polynomial time to the corresponding problems for FIXP. The $d$-player Nash problem asks, for a finite normal-form game with $d$ players and rational payoffs, for its mixed Nash equilibria (as real vectors).

1. (Theorem 18.) For every $d \ge 3$ the $d$-player Nash problem is FIXP-complete under SL-reductions; its decision, strong approximation and partial computation problems are complete for $\mathrm{FIXP}_d$, $\mathrm{FIXP}_a$ and $\mathrm{FIXP}_{pc}$ respectively. Membership holds for every $d$.
2. (Proposition 17.) The decision, existence, partial computation and strong approximation versions of all problems in FIXP are solvable in polynomial space.
3. (Theorem 22.) FIXP is unchanged if the circuits are restricted to the operations $+, \ast, \max$ with rational constants; by contrast, circuits over $+$ and $\max$ with multiplication only by rational constants define the subclass Linear-FIXP, which equals PPAD (Theorem 26).
4. (Theorem 4 and Corollary 13.) The square-root sum problem SQRT-SUM and the positive straight-line program problem PosSLP are polynomial-time many-one reducible to each of the following promise problems: given a four-player game with a unique Nash equilibrium in which a specified pure strategy has probability either $0$ or $1$, decide which; given a three-player game with a unique Nash equilibrium in which a specified pure strategy has probability either $0$ or greater than $1 - \varepsilon$, for any fixed $\varepsilon > 0$ and even for $\varepsilon = 2^{-\mathrm{poly}}$, decide which; and given a three-player game with a unique, fully mixed Nash equilibrium in which a specified pure strategy has probability either less than $\varepsilon$ or greater than $1 - \varepsilon$, with $\varepsilon = 2^{-\mathrm{poly}}$, decide which. In particular the decision problem for three-player Nash is SQRT-SUM-hard and PosSLP-hard.
5. (Corollary 14.) Given a three-player game with a unique Nash equilibrium and an index $i$ in binary, computing the $i$-th bit of a specified probability in the equilibrium is #P-hard.

## Expansion

Membership of $d$-player Nash in FIXP uses Nash's map, which is given by an algebraic formula over these operations on the product of simplices. Hardness first normalizes the domain (Lemma 16: polytopes, cubes, simplices and ellipsoids give the same class) and the circuit, and then simulates an arbitrary algebraic circuit by a three-player game: a family of auxiliary games, built from gadget subgames, forces the equilibrium probabilities of designated strategies to equal the values of the circuit's gates, including multiplication and division gates, which cannot be simulated with linear operations alone. Polynomial-space membership encodes the existence of a fixed point satisfying given bounds as a sentence of the existential theory of the reals, writing each gate as polynomial constraints, and applies a polynomial-space decision procedure, with binary search for approximation and partial computation.

The SQRT-SUM and PosSLP reductions first transform an arithmetic circuit over $+, -, \ast$ with inputs $0, 1$ into a circuit over $+, \ast, /$ with input $1/2$ whose gate values all lie in $(0, 1)$ and whose two outputs differ, the first exceeding the second exactly when the original circuit is positive; a game then computes these values in its unique equilibrium.

Key unstated prerequisites needed before this node is ready for formalization:

- Algebraic circuits over the stated basis, their domains of definition, and continuous functions on polytopes represented by them.
- Real-valued search problems, SL-reductions, and the associated decision, approximation and partial-computation problems.
- Nash's fixed-point map for finite games and its representation by an algebraic formula.
- The gadget games simulating addition, multiplication, division and constants, and their composition along a circuit.
- Polynomial-space decision procedures for the existential theory of the reals.
- The problems SQRT-SUM and PosSLP.

## Depends on

- [Nash's theorem](../exists-is-mixed-nash.md)
- [Equilibrium search problems](../../equilibrium-search-problems.md)

## Proof depends on

- [Nash's theorem](../exists-is-mixed-nash.md)
- [Equilibrium search problems](../../equilibrium-search-problems.md)
- [Computing a Nash equilibrium of a two-player game is PPAD-complete](two-player-nash-ppad-complete.md)

## Sources

- Kousha Etessami and Mihalis Yannakakis, "On the complexity of Nash equilibria and other fixed points", *SIAM Journal on Computing* 39(6), 2010, 2531–2597, [https://doi.org/10.1137/080720826](https://doi.org/10.1137/080720826) (main results, stated in the abstract).
- Kousha Etessami and Mihalis Yannakakis, "On the complexity of Nash equilibria and other fixed points", authors' journal version, [https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf) (Section 2 for search problems, the approximation and promised-gap problems and SL-reductions; Theorem 4 and Corollaries 13 and 14; Section 4 for the definition of FIXP, Lemma 16, Proposition 17 and Theorem 18; Theorem 22; Theorem 26).
