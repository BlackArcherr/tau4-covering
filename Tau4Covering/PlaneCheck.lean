module

public import Tau4Covering.PuncturedPlanes

@[expose] public section

namespace Tau4Covering.PuncturedPlanes
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private def baseData : List ℕ := [5461, 9830, 10601, 6746, 10901, 6566, 5801, 9626]
private def remaining : List (List ℕ) := [[967, 971, 979, 995, 1987, 3011, 5059, 9155], [12529, 12530, 12532, 12536, 12784, 13040, 13552, 14576], [127, 191, 319, 575, 1087, 2111, 4159, 8255], [13069, 13070, 13084, 13100, 13132, 13196, 14092, 15116], [15367, 15371, 15379, 15395, 15427, 15491, 15619, 15875], [3889, 3890, 3892, 3896, 3952, 4016, 7984, 12080]]

private theorem branch_0 : (!compatibleWith 3277 baseData || check (3277::baseData) remaining)=true := by decide +kernel
private theorem branch_1 : (!compatibleWith 3278 baseData || check (3278::baseData) remaining)=true := by decide +kernel
private theorem branch_2 : (!compatibleWith 3292 baseData || check (3292::baseData) remaining)=true := by decide +kernel
private theorem branch_3 : (!compatibleWith 3308 baseData || check (3308::baseData) remaining)=true := by decide +kernel
private theorem branch_4 : (!compatibleWith 3532 baseData || check (3532::baseData) remaining)=true := by decide +kernel
private theorem branch_5 : (!compatibleWith 3788 baseData || check (3788::baseData) remaining)=true := by decide +kernel
private theorem branch_6 : (!compatibleWith 7372 baseData || check (7372::baseData) remaining)=true := by decide +kernel
private theorem branch_7 : (!compatibleWith 11468 baseData || check (11468::baseData) remaining)=true := by decide +kernel

theorem planes_checked : check base groups=true := by
  change ([3277, 3278, 3292, 3308, 3532, 3788, 7372, 11468] : List ℕ).all (fun c => !compatibleWith c baseData || check (c::baseData) remaining)=true
  simp only [List.all_cons,List.all_nil,branch_0,branch_1,branch_2,branch_3,branch_4,branch_5,branch_6,branch_7,Bool.true_and]

/-- None of the specified replacements in the punctured binary projective space is admissible. -/
theorem no_fourteen_plane_modification (ms : List ℕ) (pick : Picks groups ms) :
    let F := family (base++ms)
    ¬((∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F,(A ∩ B ∩ D).Nonempty) ∧ CoverAtLeast F 3) :=
  no_modification_of_check planes_checked ms pick

end Tau4Covering.PuncturedPlanes
