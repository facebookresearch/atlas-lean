# The bi-infinite Post correspondence problem is Σ⁰₁-hard

Let $n,m\ge 1$ be part of the instance, put $A_n=\{1,\ldots,n\}$ and
$B_m=\{1,\ldots,m\}$, and let $h,g:A_n^*\to B_m^*$ be morphisms. For a bi-infinite word
$w=(w(i))_{i\in\mathbb Z}$, put the boundary between the images of $w(-1)$ and $w(0)$ between
output positions $-1$ and $0$, and concatenate blocks in both directions. A solution of the
*bi-infinite Post correspondence problem* ($\mathbb Z\mathrm{PCP}$) is a $w$ for which both images
are bi-infinite and, for some $S\in\mathbb Z$,

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

A set $X\subseteq\mathbb N$ is *$\Sigma^0_1$-hard under computable many-one reductions* when
for every $Y\in\Sigma^0_1$ there is a total computable function $f$ such that
$x\in Y\iff f(x)\in X$ for every $x$; equivalently, $Y\le_m X$.

**Theorem.** Under an effective coding that includes $n$, $m$ and the finite lists of images of
$h$ and $g$, the set of codes of instances with a solution to $\mathbb Z\mathrm{PCP}$ is
$\Sigma^0_1$-hard under computable many-one reductions.

The published source states that the undecidability proof of Halava, Harju and Sahla constructs a
reduction from the Turing-machine halting problem to $\mathbb Z\mathrm{PCP}$. Since the halting
problem is $\Sigma^0_1$-complete, composing that reduction with the reduction of any
$\Sigma^0_1$ predicate to halting gives the stated hardness.

## Depends on

- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [$\Sigma_1$ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Sources

- Vesa Halava, Tero Harju and Esa Sahla, "A new proof for undecidability of the bi-infinite Post
  correspondence problem", *Fundamenta Informaticae* 154(1–4) (2017), 167–176,
  doi:[10.3233/FI-2017-1558](https://doi.org/10.3233/FI-2017-1558). This is the reduction source;
  no open-access copy was located for this edit.
- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post
  correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023),
  article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): the proof of
  Theorem 5.2, p. 10, which identifies the 2017 construction as a reduction from halting to
  $\mathbb Z\mathrm{PCP}$ and draws the $\Sigma^0_1$-hardness conclusion. Read in the published
  open-access version.
