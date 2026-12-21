# Translation of S5ⁿ formulas into ATLsc

Fix $n \ge 1$, a countably infinite set $\mathrm{AP}$ of atomic propositions and $n$ distinct agent names $a_1, \dots, a_n$. For each $n$-modal formula $\Phi$ of the [product modal logic $\mathrm{S5}^n$](universal-product-s5n-models.md), define a state formula $\widehat{\Phi}$ of [$\mathrm{ATL}_{sc}$](atlsc-under-partial-observation.md) by structural recursion on $\Phi$:

- $\widehat{P} = \langle{\cdot}\varnothing{\cdot}\rangle \mathbf{X} P$ for every $P \in \mathrm{AP}$;
- $\widehat{\neg \psi} = \neg \widehat{\psi}$;
- $\widehat{\varphi \vee \psi} = \widehat{\varphi} \vee \widehat{\psi}$;
- $\widehat{\Diamond_i \psi} = \langle{\cdot} a_i {\cdot}\rangle \widehat{\psi}$ for each $i \in \{1, \dots, n\}$, where $\langle{\cdot} A {\cdot}\rangle \chi$ abbreviates $\langle{\cdot} A {\cdot}\rangle (\bot \,\mathbf{U}\, \chi)$.

The *translated $\mathrm{ATL}_{sc}$ formula* of $\Phi$ is the state formula

$$
\langle{\cdot} \overline{\varnothing} {\cdot}\rangle \widehat{\Phi},
$$

which abbreviates $\langle{\cdot} \overline{\varnothing} {\cdot}\rangle (\bot \,\mathbf{U}\, \widehat{\Phi})$. Every such formula belongs to the revocation-free fragment of $\mathrm{ATL}_{sc}$ (hence also to $\mathrm{ATL}^*_{sc}$), contains no nested $\mathbf{X}$ modality, and uses $\mathbf{U}$ only in the form $\bot \,\mathbf{U}\, \chi$.

For the memoryless variants $\mathrm{ATL}_{sc,0}$ and $\mathrm{ATL}^*_{sc,0}$, the *memoryless translated formula* $\langle{\cdot} \overline{\varnothing} {\cdot}\rangle_0 \widehat{\Phi}_0$ is defined by the same recursion with $\langle{\cdot} A {\cdot}\rangle_0$ and $\langle{\cdot} \overline{\varnothing} {\cdot}\rangle_0$ in place of $\langle{\cdot} A {\cdot}\rangle$ and $\langle{\cdot} \overline{\varnothing} {\cdot}\rangle$.

## Remarks

The source's claims beyond the statement above. Laroussinie and Markey define $\widehat{\Phi}$ with $\neg$, $\wedge$, $\widehat{P} = \langle{\cdot}\varnothing{\cdot}\rangle \mathbf{X} P$ and $\widehat{\Diamond_i \psi} = \langle{\cdot} a_i {\cdot}\rangle \widehat{\psi}$, and form the outer formula $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ (Section 5.1, p. 24, with the shorthand $\langle{\cdot} A {\cdot}\rangle \varphi_s$ defined in Section 2.1, p. 12); disjunction $\vee$ and conjunction $\wedge$ are interdefinable via $\neg$. Laroussinie, Markey and Sangnier reuse $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ in Section 5 (p. 55) and observe that it uses only Boolean operators, strategy quantifiers $\langle{\cdot} a_i {\cdot}\rangle$ ($1 \le i \le n$), and non-nested $\mathbf{X} P$. Troquard and Walther's earlier version uses $\mathrm{tr}(p) = \langle{\cdot}\varnothing{\cdot}\rangle \mathbf{X} p$, $\mathrm{tr}(\neg \varphi) = \neg \mathrm{tr}(\varphi)$, $\mathrm{tr}(\varphi \vee \psi) = \mathrm{tr}(\varphi) \vee \mathrm{tr}(\psi)$ and $\mathrm{tr}(\Diamond_i \varphi) = \langle{\cdot} i {\cdot}\rangle (\bot \,\mathbf{U}\, \mathrm{tr}(\varphi))$, with outer formula $\langle{\cdot} \Sigma_\Phi {\cdot}\rangle (\bot \,\mathbf{U}\, \mathrm{tr}(\Phi))$ where $\Sigma_\Phi$ is the set of agents occurring in $\Phi$ (Section 4.2, pp. 10–11).

## Depends on

- [Universal product S5ⁿ models and finite satisfiability](universal-product-s5n-models.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)

## Proof depends on

None.

## Sources

- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 2.1, p. 12 (the shorthand $\langle{\cdot} A {\cdot}\rangle \varphi_s$), and Section 5.1, p. 24 (definition of $\widehat{\Phi}$ and $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$).
- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.2, p. 46, and Section 5, p. 55.
- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.2, pp. 10–11 (definition of $\mathrm{tr}$ and $\langle{\cdot}\Sigma_\Phi{\cdot}\rangle (\bot \,\mathbf{U}\, \mathrm{tr}(\Phi))$).
