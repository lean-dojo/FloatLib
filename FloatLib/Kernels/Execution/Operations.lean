/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Kernels.Execution.Capability
public import FloatLib.Tactic.DeclareCapability

/-!
# Uniform operation-specific capability API

The public `Add`, `Sub`, `Mul`, `Div`, `Sqrt`, and `Fma` namespaces all derive their interfaces from
the one indexed `Capability` contract. So each namespace has the same planning and certification
surface, and each keeps the operation's natural arity.
-/

@[expose] public section

namespace FloatLib.Floats
namespace ExecFloat

open FloatLib.Numerics

universe u

variable {F : Type u} [EncodedFormat F]
    [planning : Backend.PolicyFor F]

namespace Add

declare_execfloat_capability spec for .add at F using planning.policy
declare_execfloat_capability candidates for .add at F using planning.policy
declare_execfloat_capability policy for .add at F using planning.policy
declare_execfloat_capability selected for .add at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .add at F using planning.policy
declare_execfloat_capability selectedCandidate for .add at F using planning.policy
declare_execfloat_capability binaryRun for .add at F using planning.policy
declare_execfloat_capability binaryRefinement for .add at F using planning.policy

end Add

namespace Sub

declare_execfloat_capability spec for .sub at F using planning.policy
declare_execfloat_capability candidates for .sub at F using planning.policy
declare_execfloat_capability policy for .sub at F using planning.policy
declare_execfloat_capability selected for .sub at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .sub at F using planning.policy
declare_execfloat_capability selectedCandidate for .sub at F using planning.policy
declare_execfloat_capability binaryRun for .sub at F using planning.policy
declare_execfloat_capability binaryRefinement for .sub at F using planning.policy

end Sub

namespace Mul

declare_execfloat_capability spec for .mul at F using planning.policy
declare_execfloat_capability candidates for .mul at F using planning.policy
declare_execfloat_capability policy for .mul at F using planning.policy
declare_execfloat_capability selected for .mul at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .mul at F using planning.policy
declare_execfloat_capability selectedCandidate for .mul at F using planning.policy
declare_execfloat_capability binaryRun for .mul at F using planning.policy
declare_execfloat_capability binaryRefinement for .mul at F using planning.policy

end Mul

namespace Div

declare_execfloat_capability spec for .div at F using planning.policy
declare_execfloat_capability candidates for .div at F using planning.policy
declare_execfloat_capability policy for .div at F using planning.policy
declare_execfloat_capability selected for .div at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .div at F using planning.policy
declare_execfloat_capability selectedCandidate for .div at F using planning.policy
declare_execfloat_capability binaryRun for .div at F using planning.policy
declare_execfloat_capability binaryRefinement for .div at F using planning.policy

end Div

namespace Sqrt

declare_execfloat_capability spec for .sqrt at F using planning.policy
declare_execfloat_capability candidates for .sqrt at F using planning.policy
declare_execfloat_capability policy for .sqrt at F using planning.policy
declare_execfloat_capability selected for .sqrt at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .sqrt at F using planning.policy
declare_execfloat_capability selectedCandidate for .sqrt at F using planning.policy
declare_execfloat_capability unaryRun for .sqrt at F using planning.policy
declare_execfloat_capability unaryRefinement for .sqrt at F using planning.policy

end Sqrt

namespace Fma

declare_execfloat_capability spec for .fma at F using planning.policy
declare_execfloat_capability candidates for .fma at F using planning.policy
declare_execfloat_capability policy for .fma at F using planning.policy
declare_execfloat_capability selected for .fma at F using planning.policy
declare_execfloat_capability selectedEqPlanner for .fma at F using planning.policy
declare_execfloat_capability selectedCandidate for .fma at F using planning.policy
declare_execfloat_capability ternaryRun for .fma at F using planning.policy
declare_execfloat_capability ternaryRefinement for .fma at F using planning.policy

end Fma

end ExecFloat
end FloatLib.Floats
