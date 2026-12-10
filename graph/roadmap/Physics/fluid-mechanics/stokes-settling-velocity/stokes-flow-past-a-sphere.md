# Stokes flow past a sphere

At vanishing Reynolds number, the steady flow of a viscous incompressible fluid past a fixed sphere has an explicit solution, and the force it exerts on the sphere is Stokes' drag $6\pi\mu RU$, directed along the oncoming stream.

Let $R > 0$, $\mu > 0$, $P_\infty \in \mathbb R$ and $U \in \mathbb R^3$. Write $D=\{x\in\mathbb R^3:|x|>R\}$. For $x\ne 0$, write $r=|x|$ and put

$$u(x) = U - \frac{3R}{4r}\Big(U + \frac{(U\cdot x)\,x}{r^2}\Big) - \frac{R^3}{4r^3}\Big(U - \frac{3(U\cdot x)\,x}{r^2}\Big), \qquad p(x) = P_\infty - \frac{3\mu R}{2}\,\frac{U\cdot x}{r^3} .$$

Then:

1. $u$ and $p$ are smooth on $\mathbb R^3\setminus\{0\}$ and solve the steady Stokes equations $\mu\Delta u = \nabla p$, $\nabla\cdot u = 0$ on $D$.

2. $u = 0$ on the sphere $r = R$ (no slip), and $u \to U$, $p \to P_\infty$ as $r \to \infty$.

3. With the Newtonian stress $\sigma = -pI + \mu(\nabla u + \nabla u^{\mathsf T})$ and the unit normal $n = x/R$ pointing from the sphere into the fluid, the traction on the sphere is uniform up to the ambient pressure:

    $$\sigma n = -P_\infty n + \frac{3\mu}{2R}\,U \qquad \text{on } r = R .$$

4. The traction is integrable with respect to the surface area measure $dA$ on $r=R$, and the total force of the fluid on the sphere is

    $$F = \int_{|x| = R}\sigma n\,dA = 6\pi\mu R\,U .$$

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 3.4, "Stokes Flow", Section 3.4.1, "Flow Around a Sphere", Eqs. (3.26)–(3.27), and the stress tensor (3.5), pp. 77–83; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
