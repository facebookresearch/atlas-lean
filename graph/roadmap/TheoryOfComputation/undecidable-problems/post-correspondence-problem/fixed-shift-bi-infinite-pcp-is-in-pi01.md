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

## Expansion

The published proof folds a candidate bi-infinite sequence into an $\omega$-word over
$A_n\times A_n$ and sketches a uniform deterministic Turing machine with $1'$ acceptance. It does
not address letters whose images are empty. The claim needs either a source proving the uniform
$\Pi^0_1$ upper bound for arbitrary, possibly erasing morphisms under the fixed-origin and
bi-infinite-image conventions above, or a restriction to nonerasing morphisms supported by a source.
The unrestricted hierarchy page that depends on this result must use the same resolved convention.

Problem 5.1 asks for equality “for all $i\in\mathbb Z$”; the earlier Problem 1.2 describes equality
“for all positions $i\in\mathbb Z$”. Neither passage spells out the output origin or what an erasing
morphism must do to define a bi-infinite image.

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
