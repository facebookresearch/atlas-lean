# The isomorphism problem is undecidable for finitely presented groups with quadratic Dehn function

No algorithm decides whether two finitely presented groups with quadratic Dehn function are isomorphic; there is even a fixed such group $\bar G$ for which isomorphism with $\bar G$ is undecidable.

The isomorphism problem is undecidable within the class of finitely presented groups with quadratic Dehn function. Here, for a finite presentation $\langle A \mid R \rangle$, the Dehn function $f(n)$ is the least non-decreasing function such that every word of length at most $n$ representing $1$ is freely equal to a product of at most $f(n)$ conjugates of relators and their inverses; it is quadratic when it is bounded above and below by quadratic functions up to the usual equivalence ($f \preceq g$ if $f(n) \le C g(Cn) + Cn$ for some $C$). Let $QD$ be the class of finitely presented groups with quadratic Dehn function. The isomorphism problem in $QD$ is undecidable; moreover there is a group $\bar G \in QD$ such that no algorithm decides, for a finite presentation of a group $G \in QD$, whether $G \cong \bar G$ (Theorem 1.1 of the source).

By contrast, the isomorphism problem is solvable for hyperbolic groups (Sela; Dahmani and Guirardel), which are exactly the finitely presented groups with linear Dehn function, so linear is the only Dehn function bound that makes the problem solvable.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The hub-augmented presentation from start and accept words](s-machine-hub-presentation.md)
- [Cyclic HNN presentation identifying two elements of equal finite order](cyclic-hnn-presentation.md)
- [A Dehn upper bound for HNN extensions over finite subgroups](finite-hnn-dehn-upper-bound.md)
- [Centralizers of nonidentity base elements in a malnormal HNN extension](malnormal-hnn-centralizers.md)

## Expansion

The reduction starts with a Turing machine $M_0$ whose language of accepted inputs $\alpha_k$ is not recursive. It uses the S-machine construction underlying the authors’ quadratic-Dehn group with undecidable conjugacy. The hub-augmented presentation records the last step of the base presentation; the construction still requires the simulation of $M_0$ by the S-machines in Section 2, the rule relations (3.5)–(3.7), and the diagram arguments in Section 3. In particular, the quadratic Dehn estimate for the base group (Lemma 3.21), the equivalence between acceptance and conjugacy of $W(k,k)$ to $W_{\mathrm{ac}}$ (Lemma 4.2), and the order-$L$ and torsion results (Lemmas 4.3–4.5) remain prerequisites. These include the base centralizer and disjointness properties used for rejected inputs.

The cyclic HNN page gives the general presentation used to form $G_k$; its application requires the construction of the two words and verification of their equal finite order in the base group. The general bound of Lemma 4.7 supplies the upper-bound step; the application must still justify that the resulting groups and the fixed comparison group $\bar G$ have Dehn functions equivalent to a quadratic function, not just bounded above by one. The rejected-input argument also uses the HNN torsion theorem, which puts every finite-order element into a conjugate of the base group.

Lemma 4.10 still needs both branches: for an accepted input, a change of stable letter identifies $G_k$ with the fixed extension $\bar G$ in which the stable letter commutes with $W_{\mathrm{ac}}$, and an element of order $L$ has infinite centralizer; for a rejected input, every element of order $L$ has centralizer of order $L$, by the base-group analysis and Lemma 4.9. The final step is to give the effective map from $\alpha_k$ to the finite presentation of $G_k$ and use $G_k\cong\bar G$ exactly for accepted inputs to reduce membership in the nonrecursive language to the fixed-target isomorphism problem.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Algorithmic problems in groups with quadratic Dehn function", Groups, Geometry, and Dynamics 16 (2022), no. 4, 1289–1339, https://doi.org/10.4171/GGD/694; read in arXiv:2012.10417v1 (Theorem 1.1, its proof and Lemma 4.10 of arXiv:2012.10417v1).
