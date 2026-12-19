# Cameron permutoids of a finitely presented group

Let $G$ be a group with a generating set $A$, let $\rho$ be a positive integer, and let $B_\rho$ and $B_{2\rho}$ be the sets of elements of $G$ given by words of length at most $\rho$, respectively $2\rho$, in $A^{\pm 1}$. Let $p_1$ be the identity of $B_{2\rho}$ and, for $b \in B_\rho \setminus \{1\}$, let $p_b \colon B_\rho \to B_{2\rho}$ be the restriction of left multiplication by $b$, and put $\Pi_\rho = \{p_b : b \in B_\rho\}$. Then $(\Pi_\rho; B_{2\rho})$ is a permutoid, finite when $A$ is finite, called a Cameron permutoid; for a finite presentation $\mathcal{P} = \langle A \mid R \rangle$ of $G$ it is written $\mathcal{B}_\rho(\mathcal{P})$. Moreover:

1. if $R \subseteq R'$, the natural epimorphism $G \to |\langle A \mid R' \rangle|$ induces a quotient map of permutoids $\mathcal{B}_\rho(\langle A \mid R \rangle) \to \mathcal{B}_\rho(\langle A \mid R' \rangle)$;
2. the map $p_b \mapsto b$ is an epimorphism from the universal group $\Gamma(\mathcal{B}_\rho(\mathcal{P}))$ onto $G$, and an isomorphism when $\rho$ is greater than half the length of the longest relator in $R$;
3. if $G$ is finite, $\mathcal{B}_\rho(\mathcal{P})$ is developable for every $\rho$.

Constructing $\mathcal{B}_\rho(\mathcal{P})$ from $\mathcal{P}$ needs a solution to the word problem of $G$, and constructing it for all presentations in a class needs a uniform solution (Remark 3.3 of the source).

## Depends on

- [Permutoids and their developments](permutoid.md)
- [A non-trivial developable permutoid has a universal group with a non-trivial finite quotient](developable-permutoids-give-finite-quotients-of-the-universal-group.md), for the universal group
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

None.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (Section 3: Lemma 3.1, Definition 3.2, Remark 3.3, Lemma 3.4, Lemma 3.5, Proposition 3.6, Lemma 3.7 and Corollary 3.8).
