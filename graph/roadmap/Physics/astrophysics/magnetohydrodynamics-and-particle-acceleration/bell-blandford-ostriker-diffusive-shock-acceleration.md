# Diffusive shock acceleration power law

Charged particles scattered back and forth across a shock gain energy at each crossing and escape downstream at a fixed rate. In the steady test-particle limit the accelerated spectrum is a power law in momentum whose index depends only on the shock compression ratio, independent of the scattering details.

Setting: a steady planar shock at $x = 0$ in the shock rest frame; upstream flow speed $u_1>0$ for $x<0$ and downstream speed $u_2 = u_1/r$ for $x>0$, with compression ratio $r>1$; energetic test particles with nearly isotropic phase-space density $f(x,p)$ obeying the steady diffusion–convection equation

$$
u\frac{\partial f}{\partial x} = \frac{\partial}{\partial x}\left(\kappa\frac{\partial f}{\partial x}\right) + \frac{1}{3}\frac{du}{dx}\,p\frac{\partial f}{\partial p},
$$

with spatial diffusion coefficient $\kappa(x,p)>0$; far-upstream seed distribution $f_\infty(p)$; $f$ continuous at the shock and bounded downstream; particle speed much larger than $u_1$.

**Theorem (Krymsky 1977; Axford–Leer–Skadron 1977; Bell 1978; Blandford–Ostriker 1978).** The downstream distribution is uniform in $x$ and equals

$$
f_2(p) = q\,p^{-q}\int_0^p p'^{\,q-1} f_\infty(p')\,dp', \qquad q = \frac{3r}{r-1} = \frac{3u_1}{u_1 - u_2},
$$

independently of $\kappa$. For injection at a single momentum $p_0$, $f_2(p) \propto p^{-q}$ for $p>p_0$. For a strong shock in a gas with adiabatic index $5/3$, $r = 4$ and $q = 4$, so the number density per unit energy of relativistic particles is proportional to $E^{-2}$.

## Depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)
- [Prandtl relation and Hugoniot adiabat for normal shocks](../../fluid-mechanics/oblique-shock-waves/prandtl-relation-and-hugoniot-adiabat-for-normal-shocks.md)

## Proof depends on

- [Rankine–Hugoniot jump condition for hyperbolic systems](../../fluid-mechanics/oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)

## Expansion

1. Derive the compression ratio $r = (\gamma+1)M^2/((\gamma-1)M^2 + 2)$ from the gas-dynamic jump conditions, with $r \to 4$ for $\gamma = 5/3$ and $M\to\infty$.
2. Solve the transport equation away from the shock: upstream $f = f_\infty + (f_s - f_\infty)\exp\left(\int_0^x u_1/\kappa\,dx'\right)$, downstream $f = f_s$ by boundedness.
3. Integrate across the shock to obtain the matching condition $\frac{1}{3}(u_2 - u_1)\,p\,\partial_p f_s = u_1(f_s - f_\infty)$.
4. Solve this first-order ODE in $p$ to obtain the integral formula and the index $q$.
5. Give Bell's microscopic derivation: mean fractional energy gain per crossing cycle $\frac{4}{3}(u_1 - u_2)/v$ and escape probability $4u_2/v$, yielding the same index.

## Sources

- G. F. Krymsky, Doklady Akademii Nauk SSSR 234 (1977), 1306. Diffusive acceleration at shock fronts.
- W. I. Axford, E. Leer and G. Skadron, Proceedings of the 15th International Cosmic Ray Conference (Plovdiv) 11 (1977), 132. Acceleration of cosmic rays at shock fronts.
- A. R. Bell, "The acceleration of cosmic rays in shock fronts – I", Monthly Notices of the Royal Astronomical Society 182 (1978), 147–156, doi:10.1093/mnras/182.2.147. Microscopic derivation of the power law.
- R. D. Blandford and J. P. Ostriker, "Particle acceleration by astrophysical shocks", The Astrophysical Journal 221 (1978), L29–L32. Transport-equation derivation.
- L. O'C. Drury, "An introduction to the theory of diffusive shock acceleration of energetic particles in tenuous plasmas", Reports on Progress in Physics 46 (1983), 973–1027, doi:10.1088/0034-4885/46/8/002. Steady test-particle solution with arbitrary seed spectrum.
