# Einstein field equation with matter and cosmological constant

A Lorentzian metric and a stress-energy tensor solve the Einstein equation when their curvature and matter terms balance as tensors, not just in one chosen coordinate system.

Let $(M,g)$ be a smooth four-dimensional spacetime of signature $(-,+,+,+)$ with its Levi-Civita connection. Set $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$, define $\mathrm{Ric}(Y,Z)$ by tracing $X\mapsto R(X,Y)Z$, and write $S=g^{ab}\mathrm{Ric}_{ab}$. For a smooth symmetric covariant tensor $T$, constant $\Lambda\in\mathbb R$, and gravitational coupling $\kappa=8\pi G/c^4$ with $G,c>0$, define the field equation by the tensor equality

$$
\mathrm{Ric}_{ab}-\tfrac12 Sg_{ab}+\Lambda g_{ab}=\kappa T_{ab}.
$$

Contracting with the inverse metric gives $-S+4\Lambda=\kappa\,\mathrm{tr}_g T$. Thus an empty region with $\Lambda\ne 0$ need not be Ricci-flat; in vacuum the equivalent condition is $\mathrm{Ric}=\Lambda g$. The equation is a model constraint, not an existence or uniqueness theorem for arbitrary prescribed matter.

## Depends on

None.

## Proof depends on

None.

## Expansion

Construct the inverse-metric contraction for a nondegenerate indefinite metric and the Ricci trace of its torsion-free metric connection. Check the trace reversal in four dimensions and the Ricci-flat limit when both matter and cosmological constant vanish. A positive-definite metric is not a replacement for the spacetime metric.

## Sources

- David Tong, *General Relativity*, [chapter 4](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S4.html), University of Cambridge lecture notes, §4.5.2, Eq. (4.193) (the Einstein equation with matter and cosmological constant, in units with $c = 1$), and §4.1.1 (the prefactor $c^3/16\pi G$ of the action).
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.
