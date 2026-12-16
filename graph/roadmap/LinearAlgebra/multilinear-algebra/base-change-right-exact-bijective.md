# Right-exact base change

Let R,S be commutative rings with S an R-algebra. Let a:U→V,q:V→W be R-linear and
a′:U′→V′,q′:V′→W′ S-linear, with im(a)=ker(q), im(a′)=ker(q′) and q,q′ surjective. Given
S-linear equivalences e_U:S⊗_R U≅U′, e_V:S⊗_R V≅V′ and v:S⊗_R W→W′, assume e_V∘(S⊗a)=a′∘e_U and
v∘(S⊗q)=q′∘e_V. Then v is bijective. The modules have their declared carrier universes, and no
flatness hypothesis is imposed on S. The proof applies `IsBaseChange.of_right_exact` to the
unit-coefficient maps and identifies its extension with v.
