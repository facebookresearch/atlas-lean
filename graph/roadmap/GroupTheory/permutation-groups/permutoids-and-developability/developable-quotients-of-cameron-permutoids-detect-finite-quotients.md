# Developable quotients of a Cameron permutoid detect the finite quotients of the group

Let $G$ be a group with finite presentation $\mathcal{P} = \langle A \mid R \rangle$ and let $\rho > \frac{1}{2} \max\{|r| : r \in R\}$ be an integer. The following are equivalent:

1. $G$ has a non-trivial finite quotient;
2. the Cameron permutoid $\mathcal{B}_\rho(\mathcal{P})$ has a non-trivial quotient permutoid that is developable;
3. $\mathcal{B}_\rho(\mathcal{P})$ has a non-trivial quotient permutoid with a rigid finite development;
4. $\mathcal{B}_\rho(\mathcal{P})$ has a non-trivial quotient permutoid whose associated pseudogroup is rigid and developable.

The quotients in (2) to (4) are non-trivial ones: the source's Proposition 5.4 leaves this implicit, and its proof of Proposition 4.3 lists the non-trivial quotient permutoids.

Consequently, if a class of finite presentations has a uniform solution to the word problem and developability of finite permutoids were decidable, then it would be decidable which presentations in the class present groups with a non-trivial finite quotient (Proposition 4.3 of the source): construct $\mathcal{B}_\rho(\mathcal{P})$, list representatives of its finitely many non-trivial quotient permutoids up to isomorphism, and test each for developability.

Here a permutoid is rigid if no two distinct elements agree at a point; a pseudogroup on a finite set $X$ is rigid if $f \cup g$ belongs to it whenever $f$ and $g$ do and agree at some point, and developable if $X$ embeds in a finite set $Y$ with a free action of a finite group whose restrictions include the elements of the pseudogroup.

The source's proof: a developable non-trivial quotient gives a non-trivial finite quotient of its universal group, hence of $\Gamma(\mathcal{B}_\rho(\mathcal{P})) \cong G$. Conversely a non-trivial finite quotient $\langle A \mid R' \rangle$ with $R \subseteq R'$ gives the quotient permutoid $\mathcal{B}_\rho(\langle A \mid R' \rangle)$, developed by the left multiplication action of the finite group on itself, which is free; and if the pseudogroup of a quotient is rigid and developable, the permutoid of its maximal elements, and hence the quotient, is developable (Lemma 5.3).

## Depends on

- [Permutoids and their developments](permutoid.md)
- [Cameron permutoids of a finitely presented group](cameron-permutoids.md)

## Proof depends on

- [A non-trivial developable permutoid has a universal group with a non-trivial finite quotient](developable-permutoids-give-finite-quotients-of-the-universal-group.md)
- [Cameron permutoids of a finitely presented group](cameron-permutoids.md)

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (Proposition 4.3 with its proof, Definition 5.1 and the definitions after it, Lemma 5.3 and Proposition 5.4 with their proofs).
