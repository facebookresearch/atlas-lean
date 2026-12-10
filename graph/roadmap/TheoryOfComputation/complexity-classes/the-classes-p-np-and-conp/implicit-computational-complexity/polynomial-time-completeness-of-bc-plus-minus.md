# BC± defines exactly the unary polynomial-time functions

Linearity of safe arguments costs no expressive power once two restricted constructs on safe arguments are added. The algebra $\mathrm{BC}^\pm$ still defines exactly the unary polynomial-time functions, as functions $f(x :)$ with one normal argument, and its soundness comes from an interpretation in light affine logic.

**Theorem (Murawski and Ong).** A unary function $f : \mathbb N \to \mathbb N$ is computable by a Turing machine running in time polynomial in the length of the binary representation of its input if and only if it is definable in [$\mathrm{BC}^\pm$](linear-safe-recursion-algebras.md) as a function $f(x :)$ with one normal argument and no safe arguments.

The completeness half needs a new encoding: Bellantoni and Cook's proof, and Handley's, duplicate safe arguments, which $\mathrm{BC}^\pm$ forbids. Since the proof of soundness interprets $\mathrm{BC}^\pm$ in light affine logic, completeness of $\mathrm{BC}^\pm$ yields a new proof that every unary polynomial-time function is represented by a closed light affine logic term of type $\mathrm{BINT} \multimap \S^k \mathrm{BINT}$ for some $k$.

**Shape of the argument.** *Soundness.* Every $\mathrm{BC}^-$ function has a compositional interpretation as a light affine logic term, in which the normal variables have type $\mathrm{BINT}$ and the safe variables type $\S^k \mathrm{BINT}$. The case construct and recursion on a safe argument are interpretable too, and light affine logic terms of fixed type normalize in polynomial time. *Completeness.* A polynomial clock $f_p(n :)$, a string of $p(|n|)$ ones, is defined for each polynomial $p$. Configurations of a Turing machine are encoded as numbers, with states and tape symbols coded by blocks of $L$ bits, so that each transition permutes $6L$ bits around the head. One step is a function $\operatorname{transition}(: n)$, defined by recursion on a safe argument with permutation steps: first with $\operatorname{perm}_{6L}$, which performs the move and marks it, then with $\operatorname{perm}_{2L}$, which resets the mark. The steps are iterated along the clock by linear safe recursion, $\operatorname{iterate}(0 : y) = y$ and $\operatorname{iterate}(S_i(n) : y) = \operatorname{transition}(: \operatorname{iterate}(n : y))$. The final configuration is decoded by a function $\operatorname{aux}$ defined with the case construct $\operatorname{case}_{2L}$, and $\operatorname{extract} = P^L \circ \operatorname{aux}$. A machine $g$ running in time $p(|n|)$ is then simulated by $\operatorname{extract}(\operatorname{iterate}(f_p(n :) : \operatorname{init}(n :)) :)$.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Proof depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Expansion

- Missing proof subresult (cited, not proved, in the source): polynomial-time normalization of light affine logic (source Theorem 5(i), attributed to Girard's light linear logic, Inform. and Comput. 143 (1998), and Asperti's light affine logic) — needed for the soundness direction.
- Missing proof subresult (proved in the source): the compositional interpretation of BC⁻ in light affine logic (Theorem 10) and of the case and safe-recursion constructs (Section 5.1), with the source's notion of safe and normal variables in light affine logic (Section 2, Definition 6).
- Missing proof subresult (proved in the source): encoding of polynomial clocks, Turing-machine configurations, the transition by recursion on a safe argument, and the extraction by the case construct in BC± (Sections 5.3–5.8, pp. 215–217).

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoret. Comput. Sci. 318 (2004) 197–223, publisher's version deposited in the Oxford University Research Archive](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), [doi:10.1016/j.tcs.2003.10.017](https://doi.org/10.1016/j.tcs.2003.10.017): Theorem 13 (p. 211); Section 5.1 on interpreting the case construct and recursion on safe arguments in light affine logic (pp. 211–215); Sections 5.2–5.8, completeness of BC± for PF₁, including the remark on Bellantoni–Cook's and Handley's proofs, the transition function (Section 5.5, p. 216), the extraction with the case construct (Section 5.7, p. 217) and the closing note on light affine logic (pp. 215–217); Theorem 10 (p. 205); Theorem 5, attributed to Girard, whose part (ii) represents every PF₁ function by a closed term of type BINT ⊸ §ᵏBINT (p. 203).
