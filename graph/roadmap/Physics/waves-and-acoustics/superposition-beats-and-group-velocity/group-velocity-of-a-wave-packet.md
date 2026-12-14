# Group velocity of a narrow-band wave packet

For waves with dispersion relation $\omega = \omega(k)$, the group velocity at $k_0$ is $v_g = \omega'(k_0)$ and crests move at $v_p = \omega(k_0)/k_0$. If $\omega$ is linear, or affine, on the band of a packet, its envelope translates rigidly at $v_g$, exactly; for a curved dispersion relation only the first-order (linearised) packet does, so $v_g$ is the envelope speed only approximately, for short times.

**Definition.** Let $k_0\ne0$ and let $\omega$ be a real-valued $C^1$ function on an open interval containing $[k_0-\delta,k_0+\delta]$, $\delta>0$. The group velocity at $k_0$ is $v_g = \omega'(k_0)$ and the phase velocity is $v_p = \omega(k_0)/k_0$.

**Packets.** For $a\in L^1$ supported in $[k_0-\delta,k_0+\delta]$, let $u(x,t) = \int a(k)e^{i(kx-\omega(k)t)}\,dk$ and $\mathcal A(\xi) = \int a(k)e^{i(k-k_0)\xi}\,dk$, so that $u(x,0) = e^{ik_0x}\mathcal A(x)$.

1. (Linear dispersion, exact.) If $\omega(k) = ck$ on the band, then $u(x,t) = u(x-ct,0)$ for all $x,t$: the whole wave translates without distortion, and $v_g = v_p = c$.
2. (Affine dispersion, exact.) If $\omega(k) = \omega(k_0)+v_g(k-k_0)$ on the band, then $u(x,t) = e^{i(k_0x-\omega(k_0)t)}\mathcal A(x-v_gt)$ for all $x,t$, so $|u(x,t)| = |\mathcal A(x-v_gt)|$ moves rigidly at $v_g$ while the carrier's crests move at $v_p$, which differs from $v_g$ when $\omega(k_0)\ne v_gk_0$.
3. (General dispersion, first order.) For any such $\omega$, the linearised packet $u_{\mathrm{lin}}(x,t) = \int a(k)e^{i(kx-[\omega(k_0)+v_g(k-k_0)]t)}\,dk$, obtained by replacing $\omega$ by its tangent line at $k_0$, equals $e^{i(k_0x-\omega(k_0)t)}\mathcal A(x-v_gt)$. The packet $u$ itself agrees with $u_{\mathrm{lin}}$ at $t = 0$ but not in general at later times; no bound on $u-u_{\mathrm{lin}}$ is stated here.

Examples: $\omega = ck$ gives $v_g = v_p = c$; deep-water gravity waves $\omega = \sqrt{gk}$ ($k>0$) give $v_g = v_p/2$; $\omega = \sqrt{c^2k^2+\mu^2}$ ($\mu>0$) gives $v_pv_g = c^2$ and $|v_g|<c$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is the non-dispersive case: the integrand is $a(k)e^{ik(x-ct)}$. Items 2 and 3 factor out the carrier; the remaining phase is $(k-k_0)x-(\omega(k)-\omega(k_0))t$, which equals $(k-k_0)(x-v_gt)$ when $\omega$ is affine on the band (item 2) or has been replaced by its tangent line (item 3). For curved $\omega$ the neglected term is $-(\omega(k)-\omega(k_0)-v_g(k-k_0))t$; keeping its quadratic part for a Gaussian amplitude shows the envelope still centred on $x = v_gt$ but spreading, with peak amplitude falling like $t^{-1/2}$, so the rigid translation of item 3 describes $u$ only for short times. A quantitative error bound for item 3 would be a new estimate and needs its own source before it is added. The beat pattern of two waves is the analogous two-wave case. For the relativistic example, $v_g = c^2k/\omega$ is the particle velocity $pc^2/E$ of a de Broglie wave.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 48-4 to 48-6: [Chapter 48](https://www.feynmanlectures.caltech.edu/I_48.html).
- NPTEL course *Wave Propagation in Continuous Media*, course notes, lecture 8, "Dispersion and Propagation of Wave Packets", Eq. (8.2) (exact translation for $\omega/k$ constant), Eqs. (8.3)–(8.6) (envelope at $\omega'(k_0)$ after linearising $\omega$, stated to be valid only for a small time) and Eqs. (8.7)–(8.8) (spreading Gaussian packet): [lecture 8 (PDF)](https://archive.nptel.ac.in/content/storage2/courses/112105165/lec8.pdf).
