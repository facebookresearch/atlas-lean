# Uniform interpolation property

**Definition.** Write $\alpha\Rightarrow\beta$ when the implication from formula $\alpha$ to formula $\beta$ is valid. A logic has the *uniform interpolation property* if it has the [Craig interpolation property](craig-interpolation-property.md) and satisfies the following additional condition. For every formula $\varphi$ and every specified set of nonlogical symbols serving as the common vocabulary, let $L_0$ consist of the formulas that use no nonlogical symbols outside that set. From $\varphi$ and $L_0$ alone, one can choose formulas $u,\ell$ in $L_0$ with the following properties:

- $u$ is a *strongest implicate*: $\varphi\Rightarrow u$, and $u\Rightarrow\rho$ for every formula $\rho$ in $L_0$ such that $\varphi\Rightarrow\rho$.
- $\ell$ is a *weakest implicant*: $\ell\Rightarrow\varphi$, and $\rho\Rightarrow\ell$ for every formula $\rho$ in $L_0$ such that $\rho\Rightarrow\varphi$.

## Depends on

- [Craig interpolation property](craig-interpolation-property.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi”, in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); [authors’ copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf), §8.3, p. 25, second paragraph (uniform interpolation as a strengthening of Craig interpolation, with the strongest and weakest choices in the common language).
