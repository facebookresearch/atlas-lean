# Thomason’s translation of monadic second-order consequence

There are an effective translation $\sigma$ from $\mathrm{MSO}(r)$ sentences to $\mathrm{ALC}^{\{r\}}$ concepts and a fixed $\mathrm{ALC}^{\{r\}}$ concept $C_0$ such that for all $\mathrm{MSO}(r)$ sentences $\varphi,\psi$,

$$
\varphi\models\psi\quad\Longleftrightarrow\quad C_0\sqcap\sigma(\varphi)\models_{\mathrm{fr}}\sigma(\psi).
$$

The left side ranges over unrestricted structures; the right side is consequence for validity on frames, not for validity in individual models.

## Depends on

- [Monadic second-order logic with one binary relation](../../../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-logic-one-binary-relation.md)
- [Frame consequence for ALC concepts](alc-frame-consequence.md)

## Proof depends on

- [Frames of several roles that carry the monadic second-order theory of a binary relation](frames-carrying-a-monadic-second-order-theory.md)
- [Frame consequence for several roles reduces to frame consequence for one role](frame-consequence-from-several-roles-to-one.md)

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, Theorem 20 (p. 746), attributed there to Thomason.
