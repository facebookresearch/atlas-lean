# Uniform fixed-shift bi-infinite PCP is in Π⁰₁

Let $n,m\ge 1$ be part of the instance, let $A_n=\{1,\ldots,n\}$ and
$B_m=\{1,\ldots,m\}$, let $h,g:A_n^*\to B_m^*$ be morphisms, and let $S\in\mathbb Z$.
A *bi-infinite word* over $A_n$ is a sequence $w=(w(i))_{i\in\mathbb Z}$. Extend a morphism
to $w$ by putting the boundary between the images of $w(-1)$ and $w(0)$ between output
positions $-1$ and $0$, then concatenating blocks in both directions. If the concatenation does not
cover every position of $\mathbb Z$ in both directions, it is not a bi-infinite image and $w$ is not a
solution.

The *fixed-shift bi-infinite Post correspondence problem* $\mathbb Z\mathrm{PCP}_S$ asks whether
there is such a $w$ with bi-infinite images satisfying

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

**Theorem (Finkel, Halava, Harju and Sahla).** Under an effective coding of integers, finite
alphabets and finite lists of morphism images, the set of codes of tuples $(S,n,m,h,g)$ whose
fixed-shift instance has a solution belongs to $\Pi^0_1$.

The source folds a candidate bi-infinite sequence into an $\omega$-word over
$A_n\times A_n$ and, uniformly from the fixed shift and the morphism data, constructs a
deterministic Turing machine with $1'$ acceptance whose accepted $\omega$-words are exactly the
solution codes. This is an effective $\Pi^0_1$ set of $\omega$-words, and the source invokes that
nonemptiness of such a set is a $\Pi^0_1$ property.

The source states Problem 5.1 for arbitrary morphisms and does not spell out the output origin or
the case where erasing images fail to concatenate to a bi-infinite word. The fixed boundary and
bi-infinite-image requirement above make its literal equality “for all positions $i\in\mathbb Z$”
unambiguous.

## Depends on

- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post
  correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023),
  article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): Problem 5.1 and the
  uniform machine argument in the proof of Theorem 5.2, pp. 9–10. Read in the published
  open-access version.
