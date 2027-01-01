# Velocity operators of a magnetic Bloch Hamiltonian

**Lemma (Thouless–Kohmoto–Nightingale–den Nijs, p. 406, immediately after the Hamiltonian display following Eq. (2)).** Consider noninteracting electrons of mass $m>0$ in a potential $U(x,y)$ with periods $a>0$ in $x$ and $b>0$ in $y$, and a uniform perpendicular magnetic field $B$. Use the source's sign convention: $e$ is the charge parameter in the kinetic momentum $\mathbf p-e\mathbf A$, where $\mathbf p=-i\hbar\nabla$, $\mathbf A=(0,Bx)$ is the Landau-gauge vector potential, and $h=2\pi\hbar$ is Planck's constant. Suppose the flux per potential cell in units of the flux quantum is $abeB/h=p/q$, with $p,q$ integers and $q>0$. The single-particle Hamiltonian is

$$
H=\frac{1}{2m}\left[(-i\hbar\partial_x)^2+(-i\hbar\partial_y-eBx)^2\right]+U(x,y).
$$

Take a representative $\mathbf k=(k_x,k_y)$ of the wavevector, with $k_x$ modulo $2\pi/(qa)$ and $k_y$ modulo $2\pi/b$. Write $\psi_{\mathbf k}=e^{i\theta_{\mathbf k}}u_{\mathbf k}$, where $\theta_{\mathbf k}(x,y)=k_xx+k_yy$ and the magnetic Bloch amplitude satisfies

$$
u_{\mathbf k}(x+qa,y)e^{-2\pi i p y/b}=u_{\mathbf k}(x,y+b)=u_{\mathbf k}(x,y).
$$

On functions satisfying these boundary conditions, the Bloch Hamiltonian is

$$
H(\mathbf k)=e^{-i\theta_{\mathbf k}}He^{i\theta_{\mathbf k}}
=\frac{1}{2m}\left[(-i\hbar\partial_x+\hbar k_x)^2+(-i\hbar\partial_y+\hbar k_y-eBx)^2\right]+U(x,y).
$$

Define the physical velocity before the Bloch transform as the kinetic momentum divided by the mass, $\mathbf v=m^{-1}(-i\hbar\partial_x,-i\hbar\partial_y-eBx)$. Its component on the amplitude space is $v_j(\mathbf k)=e^{-i\theta_{\mathbf k}}v_j e^{i\theta_{\mathbf k}}$. Then, as differential operators on smooth amplitudes satisfying the displayed boundary conditions, for each $j\in\{x,y\}$,

$$
v_j(\mathbf k)=\frac{1}{\hbar}\frac{\partial H(\mathbf k)}{\partial k_j}.
$$

## Sources

- D. J. Thouless, M. Kohmoto, M. P. Nightingale and M. den Nijs, "Quantized Hall Conductance in a Two-Dimensional Periodic Potential", *Physical Review Letters* 49, 405–408 (1982), [doi.org](https://doi.org/10.1103/PhysRevLett.49.405), p. 406: paragraph preceding Eq. (1) for the field, potential, and flux convention; Eqs. (1)–(2) and the intervening text for the wavevector and boundary conditions; the Hamiltonian display following Eq. (2) and the sentence immediately after it for the Hamiltonian and velocity identity.
