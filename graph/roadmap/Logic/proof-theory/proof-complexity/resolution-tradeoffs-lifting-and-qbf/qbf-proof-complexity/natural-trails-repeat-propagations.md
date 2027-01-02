# Natural trails that stop only when nothing is left to propagate, without conflict, contain the propagated literals of a trail whose decisions they contain, in QCDCL without reduction

Unit propagation in QCDCL cannot be postponed, so a natural trail over at least the same clauses that makes or implies every
decision of a trail, never reaches a conflict and stops only when nothing is left to propagate also contains every literal that trail propagated.

**Lemma.** Fix a prefix $\mathcal{Q}$ and CNF matrices $\phi \subseteq \psi$ whose
[clauses](../variable-and-total-space-of-resolution-refutatio/clause.md) never contain a variable with both signs, and write
$\Phi = \mathcal{Q} \cdot \phi$ and $\Psi = \mathcal{Q} \cdot \psi$; as throughout the source, these [QCNFs](q-resolution-calculi.md)
are false. Trails, their decision and propagated literals, and the policies $\mathsf{EXI\text{-}ANY\text{-}NO\text{-}RED}$ and
$\mathsf{NO\text{-}RED}$ are as on [the QCDCL page](qcdcl-proof-systems.md). Under $\mathsf{NO\text{-}RED}$, a clause is *unit*
under a sequence of literals when its restriction by them is a single existential literal $\ell$ or is empty, in which case
$\ell = \bot$. A $\mathsf{NO\text{-}RED}$ trail is *natural* when every entry that follows an initial part under which some
clause of its formula is unit is the literal $\ell$ of such a clause, with that clause as its antecedent, and is $\bot$ whenever
one of these clauses gives $\bot$; in particular no decision is made while a clause is unit. Now take a trail $\mathcal{T}$ for
$\Phi$ under $\mathsf{EXI\text{-}ANY\text{-}NO\text{-}RED}$ and $\mathsf{NO\text{-}RED}$, with $\alpha$ its set of decision
literals, and a natural $\mathsf{NO\text{-}RED}$ trail $\mathcal{U}$ for $\Psi$ that contains every literal of $\alpha$, does not
contain $\bot$, and stops only when no clause of $\psi$ is unit under all of $\mathcal{U}$. Then each literal propagated in
$\mathcal{T}$ belongs to $\mathcal{U}$.

## Depends on

- [QCDCL proof systems](qcdcl-proof-systems.md)
- [Q-resolution and its long-distance and universal variants](q-resolution-calculi.md)
- [Clause](../variable-and-total-space-of-resolution-refutatio/clause.md)

## Proof depends on

None.

## Expansion

- Suppose $\mathcal{U}$ has no conflict but misses some literal propagated in $\mathcal{T}$, and let $p$ be the first such
  literal in $\mathcal{T}$. Its antecedent clause lies in $\phi \subseteq \psi$, and under the part of $\mathcal{T}$ before $p$
  it restricts to the unit clause $(p)$ (Beyersdorff and Böhm, 2023, arXiv:2109.04862v5, §6, proof of Lemma 6.4, p. 2:33).
- Every literal of $\mathcal{T}$ before $p$ occurs in $\mathcal{U}$, the decisions by hypothesis and the propagated ones by the
  choice of $p$, so at some point of $\mathcal{U}$ that antecedent could propagate $p$. A natural trail that stops only when no clause is
  unit may not leave such a propagation out, so $p$ occurs in $\mathcal{U}$, against the choice of $p$ (Beyersdorff and Böhm, 2023,
  arXiv:2109.04862v5, §6, proof of Lemma 6.4, p. 2:33).

## Sources

- Olaf Beyersdorff and Benjamin Böhm, "Understanding the relative strength of QBF CDCL solvers and QBF resolution", *Logical Methods in Computer Science* 19(2:2), 2023, doi:10.46298/lmcs-19(2:2)2023, arXiv:2109.04862v5, read in this version, which carries the journal's header and page labels 2:N: §2, the conventions on clauses and QCNFs, including that every QCNF considered is false, pp. 2:9–2:10; §2.4, decisions only when no unit propagation is available, p. 2:12; §3, Definition 3.2 of unit clauses, p. 2:14, and Definition 3.4 of natural trails, p. 2:15, read as the proof of Lemma 3.12 on p. 2:19 uses it, with no decision while a clause is unit; §6, trails built until a conflict or until nothing can be propagated, p. 2:31 and Remark 6.2(2), p. 2:32; Lemma 6.4 with its proof, pp. 2:32–2:33.
