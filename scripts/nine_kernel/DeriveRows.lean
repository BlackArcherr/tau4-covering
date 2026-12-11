import Lean
import Tau4Covering.Resolution

open Lean Lean.Elab Lean.Elab.Command Tau4Covering.Resolution
namespace Tau4Covering.Derivation

def lit (n : Nat) := mkRawNatLit n

def proveRows (ns : Name) (text : String) : CoreM Unit := do
  let base := mkConst (ns ++ `Base)
  let name := fun i : String => Name.str ns ("c" ++ i)
  let ty := mkApp (mkConst ``Op) base
  let nil := mkApp (mkConst ``List.nil [.zero]) ty
  let cons := mkApp (mkConst ``List.cons [.zero]) ty
  let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let getBits := fun i => do
    let info ← getConstInfo (name i)
    pure info.type.appArg!
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let w := (line.splitOn " ").toArray
    let id := name w[0]!
    let out := mkApp2 (mkConst ``Bits.mk) (lit w[1]!.toNat!) (lit w[2]!.toNat!)
    let mut ops := nil
    for i in [:((w.size - 4)/2)] do
      let j := w.size - 2*i - 2
      let p := w[j]!
      let step := mkApp4 (mkConst ``op) base (← getBits p) (lit w[j+1]!.toNat!) (mkConst (name p))
      ops := mkApp2 cons step ops
    let value := mkApp6 (mkConst ``chain) base (← getBits w[3]!) out (mkConst (name w[3]!)) ops ok
    let type := mkApp2 (mkConst ``Entails) base out
    addDecl <| .thmDecl {name:=id, type, value, levelParams:=[]}

elab "derive_rows " data:str : command => do
  let ns ← getCurrNamespace
  liftCoreM (proveRows ns data.getString)
end Tau4Covering.Derivation
