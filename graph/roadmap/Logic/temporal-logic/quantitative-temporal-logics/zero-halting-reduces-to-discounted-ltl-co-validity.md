# Zero-halting of two-counter machines reduces to co-validity of discounted LTL with averaging

For every two-counter machine one can effectively construct a formula of discounted LTL with the average operator that has a computation of value at least one half exactly when the machine halts with both counters zero.

A *two-counter machine* $M$ is a sequence $(l_1, \ldots, l_n)$ of commands on two counters $x$ and $y$, each of the form $\mathrm{INC}(c)$, $\mathrm{DEC}(c)$, $\mathrm{GOTO}\ l_i$, $\mathrm{IF}\ c = 0\ \mathrm{GOTO}\ l_i\ \mathrm{ELSE}\ \mathrm{GOTO}\ l_j$ or $\mathrm{HALT}$, with $c \in \{x, y\}$; increment and decrement advance to the next command, and the machine never reaches a decrement at zero or falls off the program. It *$0$-halts* if its run from $\langle l_1, 0, 0 \rangle$ reaches $\mathrm{HALT}$ with both counters $0$.

**Lemma (Almagor, Boker and Kupferman).** For every nonempty set $\mathcal D$ of discounting functions and every two-counter machine $M$ one can construct a formula $\varphi_M$ of [$\mathrm{LTL}^{\mathrm{disc}\oplus}[\mathcal D]$](discounted-ltl.md) using only one chosen discounting symbol from $\mathcal D$, such that $M$ $0$-halts if and only if some infinite word $\pi$ of atomic-proposition valuations has $[\![\pi, \varphi_M]\!] \ge \tfrac12$.

## Depends on

- [Discounted LTL](discounted-ltl.md)

## Proof depends on

None.

## Proof sketch

Use the source’s division into Boolean checks and discounted comparisons. The following padded encoding makes the end cases explicit. A configuration $(l_i,m,n)$ is a block $i\,x^{m+1}y^{n+1}\#$. Each position carries exactly one symbol. Boolean LTL requires a sequence of such blocks starting with $1xy\#$, eventually reaching a halt block, and containing only separators after that block. The halt block itself must have one $x$ and one $y$. The next instruction is checked at the next block boundary; zero tests inspect whether the relevant unary block has just one letter.

At the first position of a block of $t$ letters $a$, the formula $a\,U_\eta\,\neg a$ has value $\eta(t)$. Evaluating from the next position instead gives $\eta(t-1)$. Ordinary until with Boolean guards finds the start of the $x$ or $y$ block in the present or next configuration. For example, from the start of an $x$ block, $x\,U\,(y\land\psi)$ evaluates $\psi$ at the first $y$. To reach the next configuration, first skip the $x$ and $y$ blocks up to the first separator, then advance past the next instruction symbol. The Boolean shape check makes each of these shifts unambiguous.

For two resulting values $u,v$, the comparison $({u\oplus(1-v)})\land{((1-u)\oplus v)}$ has value $\tfrac12-\tfrac12|u-v|$. Since $\eta$ is strictly decreasing, this is at least $\tfrac12$ exactly when the compared lengths are equal. For an increment compare the full current block with the shortened next block; for a decrement shorten the current block instead. The other counter is compared at full length. A decrement at zero cannot pass because the shortened block then has length zero and the next full block is nonempty. An ordinary always-formula checks the appropriate comparison at every nonhalt instruction, including the one immediately before halt. Thus a value at least $\tfrac12$ witnesses an actual zero-halting run, and such a run gives a word of that value.

## Sources

- S. Almagor, U. Boker and O. Kupferman, "Discounting in LTL", in *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2014)*, Lecture Notes in Computer Science 8413, Springer, 2014, pp. 424–439, doi:10.1007/978-3-642-54862-8_37; read as arXiv:1406.4249v2, <https://arxiv.org/abs/1406.4249v2>: the subsection "Adding the Average Operator" (two-counter machines and the $0$-halting problem), and the proof of Theorem 5 for the block encoding and threshold comparison. The padding and explicit eventual-halt condition above are refinements of the displayed construction.
