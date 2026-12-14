# Garden-of-Eden theorem for countable amenable groups

Let $G$ be a countable [amenable group](../../../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md), let $A$ be a finite nonempty alphabet, and let $\tau:A^G\to A^G$ be a [cellular automaton](../group-foundations/cellular-automata-on-groups.md). Then

$$
\tau\text{ is surjective}\quad\Longleftrightarrow\quad
\tau\text{ is pre-injective}.
$$

Pre-injectivity means that $\tau(x)=\tau(y)$ and $x,y$ differing at only finitely many sites imply $x=y$. It is not injectivity on all configurations. No quiescent letter is required.

## Proof sketch

Choose a right Følner sequence $\mathcal F=(F_n)$ using the countable Følner criterion. The image $X=\tau(A^G)$ is a nonempty subshift. Surjectivity gives $h_{\mathcal F}(X)=\log|A|$ by the full-shift count, and full image entropy implies pre-injectivity. Conversely, pre-injectivity gives full image entropy; if $X$ were proper, the proper-subshift entropy gap would contradict that equality.

This extends the Moore–Myhill theorem over $\mathbb Z^d$ stated as Theorem 4.1 in the cited survey.

## Depends on

- [Amenable group (Følner condition)](../../../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Cellular automata between subshifts over a group](../group-foundations/cellular-automata-on-groups.md)
- [Pre-injective cellular automata over a group](../group-foundations/pre-injectivity.md)

## Proof depends on

- [The countable Følner criterion](../../../../../Geometry/geometric-group-theory/amenable-groups/folner-sequences/countable-folner-criterion.md)
- [The image of a cellular automaton is a subshift](../group-foundations/image-is-a-subshift.md)
- [Entropy of the full shift](entropy-of-full-shift.md)
- [Proper nonempty subshifts have an entropy gap](proper-subshift-entropy-gap.md)
- [Pre-injective cellular automata $A^G\to A^G$ have full-entropy images](pre-injective-images-full-entropy.md)
- [Full-entropy images force pre-injectivity for cellular automata $A^G\to A^G$](full-entropy-images-pre-injective.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Theorem 5.18 and its proof, with Definition 3.14 and Example 3.15 distinguishing pre-injectivity from injectivity, and Theorem 4.1 for $\mathbb Z^d$.
- For the earlier finitely generated case, see T. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and cellular automata*, [Annales de l'Institut Fourier 49(2) (1999), 673–685](https://aif.centre-mersenne.org/item/10.5802/aif.1686.pdf), Theorem 3, pp. 679–681.
