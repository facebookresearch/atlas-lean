# $\Theta_z$ as a functional-equation pair

For $\operatorname{Im} z > 0$, Mathlib's
`WeakFEPair` with $f = g = \Theta_z$, weight $k = 1$, root number $\varepsilon = 1$ and constant
terms
$f_0 = g_0 = 1$: the functional equation is `binaryTheta_one_div`, and $\Theta_z - 1$ decays faster
than any power. For $\operatorname{Re} s > 1$, the pair's $\Lambda(s)$ is the Mellin transform of
$\Theta_z - 1$ (`WeakFEPair.hasMellin`); this supplies the theta input for the functional equation
of the Epstein zeta function.
