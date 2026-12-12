# The universal cover of a locally path-connected, semilocally simply connected space is a covering space

**The universal cover of a locally path-connected, semilocally simply connected space is a
covering space.** For such a space `X` and `x₀ : X`, the projection `UniversalCover x₀ → X` is a
covering map. Its image is the path component of `x₀` (`UniversalCover.range_proj`) and its fibres
over other points are empty (as `IsCoveringMap` allows); it is surjective when `X` is
path-connected (`UniversalCover.proj_surjective`).
