# Newton–Cartan spacetime structure

**Definition.** A Newton–Cartan spacetime is a classical spacetime $(M, t_a, h^{ab}, \nabla)$ whose curvature satisfies Trautman's conditions $R^a{}_b{}^c{}_d = R^c{}_d{}^a{}_b$ and $R^{ab}{}_{cd} = 0$; it models gravitating matter of density $\rho$ when its Ricci tensor is $R_{ab} = 4\pi\rho\, t_a t_b$, Cartan's curved form of Newton's theory.

Setting. $(M, t_a, h^{ab}, \nabla)$ is a classical spacetime as on [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md): $M$ is a smooth connected four-manifold, $t_a$ a nowhere-vanishing closed one-form, $h^{ab}$ a smooth symmetric tensor field of signature $(0, +, +, +)$ with $h^{ab} t_b = 0$, and $\nabla$ a torsion-free connection with $\nabla_a t_b = 0$ and $\nabla_a h^{bc} = 0$. The connection need not be flat. Its curvature is $R(X, Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$, with components $R^a{}_{bcd}$ defined by $(R(X, Y)Z)^a = R^a{}_{bcd} Z^b X^c Y^d$, and Ricci tensor $R_{bd} = R^a{}_{bad}$. Indices are raised only with $h^{ab}$: $R^a{}_b{}^c{}_d = h^{cm} R^a{}_{bmd}$ and $R^{ab}{}_{cd} = h^{bm} R^a{}_{mcd}$. Both conditions below are unchanged if the curvature is defined with the opposite overall sign.

1. $(M, t_a, h^{ab}, \nabla)$ is a **Newton–Cartan spacetime** if
    - (Trautman symmetry) $R^a{}_b{}^c{}_d = R^c{}_d{}^a{}_b$, and
    - (second Trautman condition) $R^{ab}{}_{cd} = 0$.
2. Given a smooth function $\rho \ge 0$ on $M$ (the mass density) and units with Newton's constant $G = 1$, a Newton–Cartan spacetime **satisfies the geometrized Poisson equation** with source $\rho$ if

    $$
    R_{ab} = 4\pi \rho\, t_a t_b .
    $$

Consequences of the definition:

- The condition $R^{ab}{}_{cd} = 0$ implies $R^{abcd} = h^{cm} h^{dn} R^{ab}{}_{mn} = 0$, that is $R(X, Y)Z = 0$ for all spacelike $X, Y, Z$. Since $\nabla$ preserves $t_a$ and $h^{ab}$, it restricts on each simultaneity slice to the Levi-Civita connection of the induced Riemannian metric, so every slice is flat.
- Every Galilean spacetime, with its flat connection, is a Newton–Cartan spacetime satisfying the geometrized Poisson equation with $\rho = 0$.
- Future-directed timelike $\nabla$-geodesics are the worldlines of freely falling test particles; there is no separate gravitational force, and gravity appears only through the curvature of $\nabla$.

## Depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)

## Proof depends on

- [Aristotelian and Galilean spacetime](aristotelian-and-galilean-spacetime.md)

## Sources

- É. Cartan, "Sur les variétés à connexion affine et la théorie de la relativité généralisée (première partie)", *Annales scientifiques de l'École Normale Supérieure* 40 (1923), 325–412.
- A. Trautman, "Foundations and current problems of general relativity", in S. Deser and K. W. Ford (eds.), *Lectures on General Relativity* (Brandeis Summer Institute in Theoretical Physics 1964), Vol. 1, Prentice-Hall, 1965, pp. 1–248.
- D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation Theory*, Chicago Lectures in Physics, University of Chicago Press, 2012, Chapter 4 (classical spacetimes and geometrized Newtonian gravitation theory, with the curvature conditions above).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §17.5 (Cartan's "Newtonian spacetime").
