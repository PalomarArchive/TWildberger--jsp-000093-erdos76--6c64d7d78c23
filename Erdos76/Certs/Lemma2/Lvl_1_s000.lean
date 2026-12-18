module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_1_s000_ok_c0 :
    (verifyParentChunk18Simd 1 0 1 0 0 layer1 shared1 layer2) :=
  (raw_nat_blocks [raw_nat_block_item [0x0, 0x4000002, 0x4000012], raw_nat_block_item []])

theorem lvl_1_s000_ok : ParentSeqVerified 1 layer1 shared1 layer2 0 1 0 0 :=
  
  (.leafSimd lvl_1_s000_ok_c0)
end Erdos76.Certs.Lemma2
