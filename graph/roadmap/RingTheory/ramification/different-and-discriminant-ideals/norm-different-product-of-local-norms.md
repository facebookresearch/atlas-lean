# The norm of the different is the product of the local norms

Let $K$ be a number field with ring of integers $\mathcal{O}_K$ and different $\mathfrak{d}_K$, and for each finite place
$v$ of $K$, above a prime $p$, let $\mathcal{O}_v$ be the completion of $\mathcal{O}_K$ at $v$ and $\mathfrak{d}_v$ the
different of $\mathcal{O}_v$ over $\mathbb{Z}_p$. For a nonzero ideal $I$ of $R = \mathcal{O}_K$ or $R = \mathcal{O}_v$ write
$N(I) = \#(R/I)$. Then

$$N(\mathfrak{d}_K) = \prod_v N(\mathfrak{d}_v),$$

the product over the finite places of $K$.

## Depends on

- [The different commutes with completion](differents-of-completions.md), for the differents $\mathfrak{d}_v$ of the completions

## Proof depends on

- [The different commutes with completion](differents-of-completions.md), for $\mathfrak{d}_K \mathcal{O}_v = \mathfrak{d}_v$
- [The norm of the different commutes with localization](map-span-norm-different-ideal-eq-localiz.md), for the localization of the norm of the different, a step toward the local factorization of the norm

## Remarks

- **Norms.** Consequently $N(\mathfrak{d}_K) = \prod_v N(\mathfrak{d}_v)$, the product over the finite places of $\#(\mathcal{O}_v/\mathfrak{d}_v)$, and
  $\lvert d_K \rvert = N(\mathfrak{d}_K)$.

## Sources

- B. Poonen, *Tate's thesis*, lecture notes for MIT 18.786 (Spring 2015), PDF of 2025-10-11,
  <https://math.mit.edu/~poonen/786/notes.pdf>: §5.3, the proof of Proposition 5.5, p. 28 (the product of the norms
  of the local differents over the finite places is the discriminant of $\mathcal{O}_K$).
- J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter III, §2 (the different and its local
  description).
