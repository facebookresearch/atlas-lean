# The mixed modification of the Post correspondence problem is undecidable

No algorithm decides whether two morphisms admit a mixed solution, in which each side may choose its morphism separately at every letter of the same input word.

**Theorem.** Fix a finite input alphabet $\Sigma$ with $|\Sigma| \ge 9$ and a binary output alphabet $\Delta$. Given two monoid morphisms $h,g : \Sigma^* \to \Delta^*$ by their images on letters, it is undecidable whether there exist a nonempty word $a_1 \cdots a_k \in \Sigma^+$ and morphisms $h_i,g_i \in \{h,g\}$, for $1 \le i \le k$, such that

$$
h_1(a_1) \cdots h_k(a_k) = g_1(a_1) \cdots g_k(a_k)
$$

and $h_j \ne g_j$ for at least one index $j$. The inequality refers to the chosen morphisms themselves, not their values on $a_j$.

The reduction from ordinary PCP adds two letters to the seven-letter input alphabet. It inserts a separator before each output letter on one side and after each output letter on the other, with distinguished start and end markers. In a shortest mixed solution, those markers force the two choices to stay consistent throughout the word, up to swapping the two sides. The additional output symbols can be recoded by an injective binary word morphism, which preserves and reflects equality of concatenations.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for Claus instances of size 7](pcp-is-undecidable-for-claus-instances-of-size-7.md)
- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)
- [The unary code of an injective indexing is uniquely decodable](unary-hom-injective.md)

## Sources

- J. Cassaigne, T. Harju and J. Karhumäki, “On the undecidability of freeness of matrix semigroups”, *International Journal of Algebra and Computation* 9 (1999), 295–305, [doi:10.1142/S0218196799000199](https://doi.org/10.1142/S0218196799000199). Section 2, equation (3) and Theorem 1, and the seven-letter starting bound in the discussion after Theorem 2, in the [authors' version dated 25 May 1999](http://iml.univ-mrs.fr/~cassaign/publis/freeness.pdf).
- V. Halava, T. Harju and M. Hirvensalo, “Undecidability bounds for integer matrices using Claus instances”, *International Journal of Foundations of Computer Science* 18(5) (2007), 931–948, [doi:10.1142/S0129054107005066](https://doi.org/10.1142/S0129054107005066). Theorem 5 in the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf) gives undecidability of PCP for Claus instances of size seven.
- P. C. Bell, “Polynomially ambiguous probabilistic automata on restricted languages”, *Journal of Computer and System Sciences* 127 (2022), 53–65, [doi:10.1016/j.jcss.2022.02.002](https://doi.org/10.1016/j.jcss.2022.02.002). Problem 7 and Theorem 8 in [arXiv:1902.09407v3](https://arxiv.org/abs/1902.09407v3) give the binary output alphabet and the input alphabet bound.
