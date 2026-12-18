# The conjugate Post correspondence problem

Let $A$ and $B$ be finite alphabets and let $h,g:A^*\to B^*$ be monoid morphisms. Two words $x,y\in B^*$ are *conjugate* when $x=pq$ and $y=qp$ for some $p,q\in B^*$. A solution of the *conjugate Post correspondence problem* for $(h,g)$ is a nonempty word $w\in A^+$ for which $h(w)$ and $g(w)$ are conjugate. The decision problem asks whether such a solution exists.

This differs from [finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md) only in the matching condition: ordinary PCP requires $h(w)=g(w)$, whereas conjugate PCP allows one cyclic cut of the two images. It does not ask whether the morphisms themselves are conjugate.

## Depends on

- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)

## Proof depends on

None.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: Problem 1.3 on p. 2 of the published version.
