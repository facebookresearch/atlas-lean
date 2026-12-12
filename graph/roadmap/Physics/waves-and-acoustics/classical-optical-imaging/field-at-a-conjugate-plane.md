# Field of a finite pupil at a conjugate plane

For an axial point object and an ideal thin lens, the scalar Fresnel field in the real conjugate plane is proportional to the Fourier transform of the pupil function in the lens plane, evaluated at image displacement divided by wavelength times image distance, with a quadratic output phase. The thin-lens imaging condition cancels the quadratic phase inside the pupil integral.

Let $s,q,f,\lambda>0$ with $1/s+1/q=1/f$. Work in air, with light traveling from $z=-s$ through the lens at $z=0$ to $z=q$, time convention $e^{-i\omega t}$ and $k=2\pi/\lambda$. Use one polarization, small angles and a thin lens with quadratic phase. Let $P$ be a bounded, measurable complex pupil of bounded support in the lens plane; its amplitude transmission and any additional phase are included in $P$. Write $\xi$ and $x$ for two-dimensional transverse coordinates in the pupil and image planes. Use the Fourier convention

$$
\widehat P(\nu)=\int_{\mathbb R^2}P(\xi)e^{-2\pi i\nu\cdot\xi}\,d^2\xi.
$$

Approximate the incident spherical wave at the pupil by $U_0 e^{ik|\xi|^2/(2s)}$, where $U_0$ is a constant complex amplitude including the propagation phase to the lens center. Multiply by $P(\xi)e^{-ik|\xi|^2/(2f)}$ and propagate to the image using the Fresnel kernel. In this model the field is

$$
U(x)=\frac{U_0 e^{ikq}}{i\lambda q}\, e^{ik|x|^2/(2q)}\widehat P\!\left(\frac{x}{\lambda q}\right).
$$

Indeed, expanding $|x-\xi|^2$ in the propagation phase leaves a quadratic pupil phase with coefficient $k(1/s-1/f+1/q)/2=0$ and a linear phase $-k x\cdot\xi/q$. The integral is absolutely convergent. This is not a free-space far-field assumption: it is the incoming curvature **and** lens power that remove the pupil chirp. Away from the conjugate plane, the quadratic pupil term remains. The phase outside the integral disappears in $|U|^2$, but cannot in general be discarded when adding different complex fields.

## Depends on

- [Thin-lens equation and lensmaker's formula](../geometrical-optics/thin-lens-equation.md)
- [Fresnel diffraction field of a planar screen](../fresnel-diffraction/fresnel-diffraction-field-of-a-planar-screen.md)

## Proof depends on

- [Thin-lens equation and lensmaker's formula](../geometrical-optics/thin-lens-equation.md)
- [Fresnel diffraction field of a planar screen](../fresnel-diffraction/fresnel-diffraction-field-of-a-planar-screen.md)

## Sources

- S. Konijnenberg, A. J. L. Adam and H. P. Urbach, *Interactive Optics*, TU Delft, [“Fresnel Approximation”](https://interactivetextbooks.tudelft.nl/interactive-optics/content/Chap6_Diffraction/DiffractiveOptics_2022_01Clean.html#fresnel-approximation), [“Focusing of a Parallel Beam”](https://interactivetextbooks.tudelft.nl/interactive-optics/content/Chap6_Diffraction/DiffractiveOptics_2022_01Clean.html#focusing-of-a-parallel-beam) (thin-lens phase and transform), and [“Imaging by a lens”](https://interactivetextbooks.tudelft.nl/interactive-optics/content/Chap6_Diffraction/DiffractiveOptics_2022_01Clean.html#imaging-by-a-lens) (finite object distance, Eq. 449). Here the Fresnel kernel acts on the point-source pupil field, rather than the collimated illumination of the screen example.
