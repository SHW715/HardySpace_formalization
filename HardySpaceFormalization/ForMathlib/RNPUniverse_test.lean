import HardySpaceFormalization.ForMathlib.RNP_hand
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory

namespace RNPUniverseExperiment

-- The points of Ω are types in Type 0, so Ω itself is in Type 1.
abbrev Ω := Type
local instance : MeasurableSpace Ω := ⊤

noncomputable def ν : Measure Ω := Measure.dirac Bool + Measure.dirac (Fin 6)

local instance : SigmaFinite ν := by
  unfold ν
  infer_instance

-- The two levels match the domain of ν and the value space ℝ, respectively.
example [HasRadonNikodymProperty.{1, 0} ℝ] : ν.HasRadonNikodymProperty ℝ :=
  HasRadonNikodymProperty.out ν

-- With a shared universe, ℝ forces both levels to be 0. Remove the expected-message block
-- and `#guard_msgs in` to see the error. Then change the first level to 1 to make it pass.
/--
error: failed to synthesize instance of type class
  HasRadonNikodymProperty.{1, 0} ℝ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
set_option pp.universes true in
example [HasRadonNikodymProperty.{0, 0} ℝ] : ν.HasRadonNikodymProperty ℝ :=
  HasRadonNikodymProperty.out ν

end RNPUniverseExperiment
