# The mixed modification of the Post correspondence problem is undecidable

Let $\Sigma$ have $n$ letters and let $\Delta = \{a,b\}$ have two. The input consists of two monoid morphisms
$h,g : \Sigma^* \to \Delta^*$, specified by the pair of words $h(x),g(x)$ for each letter $x \in \Sigma$.

The mixed modification of the [Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
asks whether there are a nonempty word $x_1 \cdots x_k$ over $\Sigma$ and two sequences of morphisms
$h_1,\ldots,h_k$ and $g_1,\ldots,g_k$ with $h_j,g_j \in \{h,g\}$ for every $j$, such that

$$
h_1(x_1) \cdots h_k(x_k) = g_1(x_1) \cdots g_k(x_k)
$$

and $h_j \ne g_j$ for at least one position $j$. The choices may vary from one occurrence of a letter to the next.

**Theorem.** For each fixed $n \ge 9$ this problem is undecidable (Cassaigne, Karhumäki and Harju).
For $n = 9$ it remains undecidable when the input is restricted to
[Claus instances](../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)
(Halava, Harju and Hirvensalo).

## Depends on

- [The Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md), for its definition of a Claus instance
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite PCP solutions in the morphism presentation](../../../undecidable-problems/post-correspondence-problem/pcp-iff-exists-nonempty-word.md)
- [The unary code of an injective indexing is uniquely decodable](../../../undecidable-problems/post-correspondence-problem/unary-hom-injective.md)

## Proof sketch

For $n = 9$, the reduction starts from the seven-letter Post correspondence problem with both images of every letter nonempty, and
adds two letters to the input alphabet. It inserts a separator before each output letter on one side and after each output letter on the other, with distinguished start and
end markers. In a shortest mixed solution these markers force one side to choose $h$ and the other side $g$ at every letter, up to
swapping the sides. The additional output symbols are recoded by an injective morphism into binary words, which preserves and
reflects equality of the concatenations. For $n > 9$, give each further input letter the two images of one of the nine.

## Expansion

A good expansion gives the reduction of the sketch as a page of its own, the seven-letter starting result for morphisms without empty images (the linked definition allows them), and the reduction behind the Claus restriction for nine letters.

## Sources

- J. Cassaigne, T. Harju and J. Karhumäki, "On the undecidability of freeness of matrix semigroups", *International Journal of Algebra and Computation* 9 (1999), 295–305, doi:[10.1142/S0218196799000199](https://doi.org/10.1142/S0218196799000199); in the [authors' version dated 25 May 1999](http://iml.univ-mrs.fr/~cassaign/publis/freeness.pdf), Section 2, equation (3) and Theorem 1, and the seven-letter starting bound in the discussion after Theorem 2.
- Y. Matiyasevich and G. Sénizergues, "Decision problems for semi-Thue systems with a few rules", *Theoretical Computer Science* 330(1) (2005), 145–169, doi:[10.1016/j.tcs.2004.09.016](https://doi.org/10.1016/j.tcs.2004.09.016), for the seven-letter starting result (not read; unverified, including that no image is empty).
- V. Halava, T. Harju and M. Hirvensalo, "Undecidability bounds for integer matrices using Claus instances", *International Journal of Foundations of Computer Science* 18(5) (2007), 931–948, doi:[10.1142/S0129054107005066](https://doi.org/10.1142/S0129054107005066); Theorem 5 in the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf), for Claus instances of size seven.
- P. C. Bell and M. Hirvensalo, "On injectivity of quantum finite automata", *Journal of Computer and System Sciences* 122:19–33, 2021, doi:10.1016/j.jcss.2021.05.002; numbering of the version arXiv:1907.01471v2: Theorems 1 and 2 (the mixed modification of the Post correspondence problem).
