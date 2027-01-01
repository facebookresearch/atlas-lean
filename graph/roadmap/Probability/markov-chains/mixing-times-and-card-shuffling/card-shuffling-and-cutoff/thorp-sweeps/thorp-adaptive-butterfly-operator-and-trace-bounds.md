# Adaptive butterfly operator and fourth-trace bounds

There are absolute $c,c',C,c_0>0$ such that for all dimensions $d$, all relabelled Specht spaces on $2^d$ slots, and either butterfly orientation, with $L=L(N,k)$,

$$
\|TT^{\ast}\|\le e^{-cL},\qquad
\operatorname{Tr}((TT^{\ast})^4)\le e^{-c'\log D+CL},\qquad
\|T\|\le e^{-c_0(\log D+L)}.
$$

The trace is unnormalized; the fourth power is of the positive square, not of the unsymmetrized sweep.

## Depends on

- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md)

## Proof depends on

The proof combines level contraction, dimension contraction, and a fourth-trace bound. The dimension and level estimates are both needed for the final norm bound.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L267-L288).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Adaptive/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
