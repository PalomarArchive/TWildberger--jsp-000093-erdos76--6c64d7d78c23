module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_2_s000_ok_c0 :
    (verifyParentChunk18Simd 2 0 1 0 0 layer2 shared2 layer3) :=
  (raw_nat_blocks [raw_nat_block_item [0x10, 0x20, 0x1, 0x104000002, 0x20, 0x100200002, 0x80400012], raw_nat_block_item [], raw_nat_block_item [0x1, 0x1, 0x400, 0x4]])

theorem lvl_2_s000_ok : ParentSeqVerified 2 layer2 shared2 layer3 0 1 0 0 :=
  
  (.leafSimd lvl_2_s000_ok_c0)
end Erdos76.Certs.Lemma2
