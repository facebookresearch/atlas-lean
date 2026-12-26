# Accessible volume of a sharp flux-limited survey

An unresolved pair of equally luminous stars is twice as bright as one of its components at the same positive distance. A flux cut therefore admits such pairs from a larger volume. Count each pair as one source.

**Statement (single stars and unresolved twins).** In the model of Bouma, Masuda and Winn, single stars of band luminosity $L>0$ and unresolved binary systems of luminosity $2L$ have spatially uniform mean number densities $n_s>0$ and $n_b\geq0$, respectively. The parameters are real numbers, and both populations occupy the same survey footprint of positive solid angle $\Omega>0$. Adopt the [inverse-square flux model](distance-modulus.md) in transparent Euclidean space and count sources above the same sharp flux threshold $F_0>0$, without another distance cut.

At every real distance $d>0$, the fluxes are $F_s(d)=L/(4\pi d^2)$ and $F_b(d)=2L/(4\pi d^2)=2F_s(d)$. Put $d_0=\sqrt{L/(4\pi F_0)}$ and $d_b=\sqrt{2}\,d_0$. Then $0<d_0<d_b$, and the strict flux cut admits single stars exactly when $0<d<d_0$ and twin systems exactly when $0<d<d_b$. At the limiting distances, $F_s(d_0)=F_b(d_b)=F_0$, so neither limiting distance is included in the sample.

Define the accessible volumes by $V_s=\int_0^{d_0}\Omega r^2\,dr$ and $V_b=\int_0^{d_b}\Omega r^2\,dr$. Then $V_s=\Omega d_0^3/3$, $V_b=\Omega d_b^3/3$, and $V_s<V_b$. Define the expected counts by $\mathbb E[N_s]=n_sV_s$ and $\mathbb E[N_b]=n_bV_b$. They satisfy $\mathbb E[N_s]>0$, $\mathbb E[N_b]\geq0$, and

$$
\frac{\mathbb E[N_b]}{\mathbb E[N_s]}=\frac{n_b}{n_s}\,2^{3/2}.
$$

Here $N_b$ counts systems, not binary components or transits.

## Expansion

**Worked stellar survey.** For any class of isotropic sources of fixed band luminosity $L$, solve $L/(4\pi d^2)>F_0$ at $d>0$ to get $d<d_{\max}=\sqrt{L/(4\pi F_0)}$. In a measurable footprint of solid angle $0<\Omega\leq4\pi$, integration over radial shells gives

$$
V_{\max}(L)=\int_0^{d_{\max}}\Omega r^2\,dr=\frac{\Omega}{3}\left(\frac{L}{4\pi F_0}\right)^{3/2}.
$$

What if sources exactly at the flux limit are counted too? At fixed $L$, the extra positions lie on the sphere $r=d_{\max}$ within the footprint. That surface has zero three-dimensional volume. Including it therefore adds no accessible volume and, at uniform mean number density, zero expected sources.

Multiply by each class's mean number density to obtain its expected count. Doubling $L$ gives the twin-system result above. As a separate exercise, compare two equally abundant classes with luminosities $L$ and $4L$: the brighter class reaches twice as far and has eight times the expected count. This is not a prediction of the counts in any one catalog. Extinction, confusion or a direction-dependent threshold changes the accessible region.

## Sources

- L. G. Bouma, K. Masuda and J. N. Winn, [*Biases in Planet Occurrence Caused by Unresolved Binaries in Transit Surveys*](https://doi.org/10.3847/1538-3881/aabfb8), *Astronomical Journal* **155**, 244 (2018). [§3.1, Eqs. (3)–(5) and Fig. 1](https://arxiv.org/pdf/1804.07764): limiting distances and the relative numbers of apparently searchable twin systems and single stars. Section 3.3, Eqs. (17)–(18), weights binaries with unequal component luminosities by the total-to-primary luminosity ratio to the $3/2$ power.
- B. Binggeli, A. Sandage and G. A. Tammann, *The Luminosity Function of Galaxies* (1988), [§3.2.1, the classical method](https://ned.ipac.caltech.edu/level5/Sept01/Binggeli/Bin3_2.html): the related accessible-volume definition for a magnitude-limited field-galaxy sample, including survey exclusions and Galactic absorption. This is not the source of the stellar binary count.
