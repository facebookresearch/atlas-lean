# Injective reductions from Turing machines on infinite words to Büchi tiling systems

The $\omega$-language of a Turing machine, written on the first row of an infinite picture, is Büchi-recognized by a tiling system computed injectively from the machine, alone or together with every picture not of that form.

Let $\Sigma=\{a,b\}$. For $\sigma\in\Sigma^\omega$ let $\sigma^a$ be the $\omega$-picture with $\sigma^a(i,1)=\sigma(i)$ and $\sigma^a(i,j)=a$ for all $i\ge1$ and $j\ge2$, and for $L\subseteq\Sigma^\omega$ put $L^a=\{\sigma^a:\sigma\in L\}$. Let $(M_z)_{z\in\mathbb N}$ be the numbering of [Turing machines accepting infinite words](turing-machines-on-infinite-words.md) over $\Sigma$, with $\omega$-languages $L(M_z)$, and $(T_z)_{z\in\mathbb N}$ the numbering of [Büchi tiling systems](tiling-systems-on-infinite-pictures.md) over $\Sigma$, with Büchi-recognized languages $L_B(T_z)$. Then there are injective computable functions $K,H\colon\mathbb N\to\mathbb N$ such that, for every $z$,

$$
L(M_z)^a=L_B(T_{K(z)}),\qquad L(M_z)^a\cup\bigl(\Sigma^{\omega,\omega}\setminus(\Sigma^\omega)^a\bigr)=L_B(T_{H(z)}).
$$

## Depends on

- [Tiling systems and their acceptance conditions on infinite pictures](tiling-systems-on-infinite-pictures.md)
- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability

## Proof depends on

None.

## Expansion

A good expansion adds pages for the normal form of Turing machines on infinite words used here (Cohen and Gold, as recalled after Definition 5.3), for the tiles that simulate a machine row by row (Lemma 5.4), for the Büchi-recognizability of $\Sigma^{\omega,\omega}\setminus(\Sigma^\omega)^a$ and closure under finite unions (before Lemma 5.7), and for the effectiveness and injectivity of $K$ and $H$ (Lemmas 5.5 and 5.8).

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: Lemma 5.4 with its proof, and Lemmas 5.5, 5.7 and 5.8.
