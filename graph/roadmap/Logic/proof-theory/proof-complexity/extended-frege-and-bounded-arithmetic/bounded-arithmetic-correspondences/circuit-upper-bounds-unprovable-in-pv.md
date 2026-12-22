# Circuit upper bounds unprovable in Cook's theory PV

For every $k\ge1$ there is a polynomial-time language that Cook's theory PV cannot prove to have circuits of size $O(n^k)$; equivalently, it is consistent with PV that this language is not in $\mathsf{SIZE}(n^k)$ (Krajíček and Oliveira).

PV is the theory whose language has a function symbol for every polynomial-time algorithm, the algorithms being built up by limited recursion on notation in the sense of Cobham, and whose axioms are universal sentences saying how the algorithms are defined in terms of one another (Cook's equational theory, recast as a first-order theory with universal axioms). Given integers $k,c\ge 1$ and a unary function symbol $f$ of PV, write $\mathrm{UP}_{k,c}(f)$ for the sentence

$$
\forall 1^{(n)}\ \exists\,\text{circuit } C_n\ \big(|C_n|\le c\,n^k\big)\ \forall x\ \big(|x|=n\to(f(x)\neq 0\leftrightarrow C_n(x)=1)\big),
$$

where $|C_n|$ is the number of gates of $C_n$ and $\forall 1^{(n)}$ quantifies over strings of $n$ ones.

**Theorem (Krajíček–Oliveira).** For each $k\ge 1$, some unary function symbol $h$ of PV is such that, whatever the constant $c\ge 1$, PV does not prove $\mathrm{UP}_{k,c}(h)$.

**Corollary.** For each $k\ge 1$, some unary function symbol $h$ of PV and some model $M_k$ of PV are such that $M_k\vDash\neg\mathrm{UP}_{k,c}(h)$ for all $c\ge1$.

The theorem remains true if PV is extended by any set of true universal sentences.

## Expansion

The proof adapts the Santhanam–Williams theorem that $\mathsf P$ has no polynomial-time uniform circuits of size $O(n^k)$. If PV proved $\mathrm{UP}_{k,c}(g)$ for a language $g$ in $\mathrm{DTIME}(n^{3k})$ that diagonalizes against time $n^{3k-1}$ algorithms with $n^{2/3}$ bits of advice, the KPT witnessing theorem for universal theories would give finitely many polynomial-time functions $f_1,\dots,f_r$ such that PV proves that one of them outputs a correct small circuit after seeing the previous counterexamples. Herbrand's theorem converts the uniform circuit lower bound, formalized in PV, into polynomial-time functions producing counterexamples, and an induction on $r$ removes the disjuncts one by one; one of the finitely many provability assumptions used must fail. The argument is non-constructive: the hard language may depend on a hypothetical proof.

## Depends on

- [The class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Cook's theory PV of polynomial-time reasoning](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/bounded-arithmetic-and-witnessing/cooks-theory-pv.md)

## Proof depends on

- [The KPT witnessing theorem](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/bounded-arithmetic-and-witnessing/kpt-witnessing-theorem.md)

## Sources

- Jan Krajíček and Igor Carboni Oliveira, "Unprovability of circuit upper bounds in Cook's theory PV", *Logical Methods in Computer Science* 13(1):4, 2017, doi:10.23638/LMCS-13(1:4)2017, arXiv:1605.00263v3 (Section 2: the theory PV, the sentence $\mathrm{UP}_{k,c}$ (2.1), Theorem 2.1, Corollary 2.3; Section 3: Lemmas 3.1 to 3.3; Section 4: Theorem 4.1 (KPT witnessing) and the proof of Theorem 2.1).
- Paul Beame and Toniann Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65, 1998; reprinted in *Current Trends in Theoretical Computer Science*, World Scientific, 2001; ECCC report TR98-067, <https://eccc.weizmann.ac.il/report/1998/067/> (Section 2.3: PV and $S^1_2$ as polynomial-time proof systems corresponding to extended Frege).
