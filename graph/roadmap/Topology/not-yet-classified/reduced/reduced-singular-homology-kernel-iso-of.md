# Reduced Singular Homology Kernel Iso Of Contractible Target

For a map `f : A ⟶ X` with contractible target `X`, reduced homology of `A`
is the kernel of the induced map on ordinary singular homology.
It starts with `reducedSingularHomologyObjIso`, rewrites the augmentation at `A`
as `Hₙ(f) ≫ augmentation at X` by naturality of `singularHomologyAugmentation`
(`pointSingularHomologyFunctor` is trivial on maps), uses `kernelIsoOfEq` for
that equality, then removes the augmentation at `X` via `kernelCompMono`
since the contractible instance makes it an iso hence mono.
